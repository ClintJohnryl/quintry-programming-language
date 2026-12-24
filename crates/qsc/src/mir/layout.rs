//! Memory layout of aggregate types for native code generation.
//!
//! This is the executable specification of `docs/REPRESENTATION.md` and is
//! independent of Cranelift: the backend asks this module for sizes, offsets
//! and projected types instead of computing them itself.
//!
//! Layout rules:
//! - scalars use their natural size/alignment;
//! - structs and tuples are declaration-ordered fields with padding;
//! - enums are `u32 discriminant` + aligned payload area sized by the largest
//!   variant;
//! - recursive (infinite-size) types and oversized aggregates are rejected.

use super::{AdtId, AdtKind, MirProgram, MirType, Projection};

/// Pointer size of the supported 64-bit targets.
pub const POINTER_SIZE: u64 = 8;
/// Size of the enum discriminant.
pub const DISCRIMINANT_SIZE: u64 = 4;
/// Aggregates larger than this cannot be addressed with 32-bit offsets.
pub const MAX_OBJECT_SIZE: u64 = i32::MAX as u64;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutError {
    pub message: String,
}

impl LayoutError {
    fn new(message: impl Into<String>) -> Self {
        LayoutError {
            message: message.into(),
        }
    }
}

impl std::fmt::Display for LayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

/// Size and alignment of a concrete MIR type.
pub fn layout_of(program: &MirProgram, ty: &MirType) -> Result<Layout, LayoutError> {
    let mut visiting = Vec::new();
    layout_with(program, ty, &mut visiting)
}

fn layout_with(
    program: &MirProgram,
    ty: &MirType,
    visiting: &mut Vec<MirType>,
) -> Result<Layout, LayoutError> {
    if visiting.contains(ty) {
        return Err(LayoutError::new(format!(
            "type `{}` is recursive and has infinite size",
            program.type_text(ty)
        )));
    }
    visiting.push(ty.clone());
    let result = match ty {
        MirType::Int => Ok(Layout { size: 8, align: 8 }),
        MirType::Bool => Ok(Layout { size: 1, align: 1 }),
        MirType::Unit | MirType::Never => Ok(Layout { size: 0, align: 1 }),
        // `Text` is a pointer to a length-prefixed UTF-8 buffer.
        MirType::Fn { .. } | MirType::Ref { .. } | MirType::Text => Ok(Layout {
            size: POINTER_SIZE,
            align: POINTER_SIZE,
        }),
        MirType::Tuple(elems) => fields_layout(program, elems, visiting),
        MirType::Adt(adt) => {
            let info = &program.adts[adt.0 as usize];
            match info.kind {
                AdtKind::Struct => fields_layout(program, &info.fields, visiting),
                AdtKind::Enum => enum_layout(program, *adt, visiting),
            }
        }
        MirType::Error => Err(LayoutError::new("cannot lay out an erroneous type")),
    };
    visiting.pop();
    result
}

fn fields_layout(
    program: &MirProgram,
    fields: &[MirType],
    visiting: &mut Vec<MirType>,
) -> Result<Layout, LayoutError> {
    let mut size = 0u64;
    let mut align = 1u64;
    for field in fields {
        let layout = layout_with(program, field, visiting)?;
        let offset = align_up(size, layout.align)?;
        size = offset
            .checked_add(layout.size)
            .ok_or_else(|| LayoutError::new("aggregate size overflow"))?;
        if size > MAX_OBJECT_SIZE {
            return Err(LayoutError::new("aggregate is too large to represent"));
        }
        align = align.max(layout.align);
    }
    Ok(Layout {
        size: align_up(size, align)?,
        align,
    })
}

fn enum_layout(
    program: &MirProgram,
    adt: AdtId,
    visiting: &mut Vec<MirType>,
) -> Result<Layout, LayoutError> {
    let info = &program.adts[adt.0 as usize];
    let mut payload_size = 0u64;
    let mut payload_align = 1u64;
    for variant in &info.variants {
        let layout = fields_layout(program, &variant.fields, visiting)?;
        payload_size = payload_size.max(layout.size);
        payload_align = payload_align.max(layout.align);
    }
    let payload_offset = align_up(DISCRIMINANT_SIZE, payload_align)?;
    let align = payload_align.max(DISCRIMINANT_SIZE);
    let size = align_up(
        payload_offset
            .checked_add(payload_size)
            .ok_or_else(|| LayoutError::new("enum size overflow"))?,
        align,
    )?;
    if size > MAX_OBJECT_SIZE {
        return Err(LayoutError::new("enum is too large to represent"));
    }
    Ok(Layout { size, align })
}

fn align_up(value: u64, align: u64) -> Result<u64, LayoutError> {
    if align == 0 || !align.is_power_of_two() {
        return Err(LayoutError::new(format!("invalid alignment {align}")));
    }
    value
        .checked_add(align - 1)
        .map(|value| value & !(align - 1))
        .ok_or_else(|| LayoutError::new("alignment overflow"))
}

/// Offset of field `index` in a struct or tuple type.
pub fn field_offset(program: &MirProgram, ty: &MirType, index: u32) -> Result<u64, LayoutError> {
    let fields: &[MirType] = match ty {
        MirType::Tuple(elems) => elems,
        MirType::Adt(adt) => match program.adts[adt.0 as usize].kind {
            AdtKind::Struct => &program.adts[adt.0 as usize].fields,
            AdtKind::Enum => {
                return Err(LayoutError::new(
                    "field offset of an enum requires a variant",
                ));
            }
        },
        _ => {
            return Err(LayoutError::new(
                "field offset requires a struct or tuple type",
            ));
        }
    };
    fields_offset(program, fields, index)
}

/// Offset of element `index` within a field list.
pub fn fields_offset(
    program: &MirProgram,
    fields: &[MirType],
    index: u32,
) -> Result<u64, LayoutError> {
    if index as usize >= fields.len() {
        return Err(LayoutError::new(format!(
            "field index {index} is out of bounds"
        )));
    }
    let mut offset = 0u64;
    for (position, field) in fields.iter().enumerate() {
        let layout = layout_of(program, field)?;
        offset = align_up(offset, layout.align)?;
        if position == index as usize {
            return Ok(offset);
        }
        offset = offset
            .checked_add(layout.size)
            .ok_or_else(|| LayoutError::new("aggregate size overflow"))?;
    }
    unreachable!("index was bounds-checked")
}

/// Type of field `index` in a struct or tuple type.
pub fn field_type(program: &MirProgram, ty: &MirType, index: u32) -> Result<MirType, LayoutError> {
    match ty {
        MirType::Tuple(elems) => elems
            .get(index as usize)
            .cloned()
            .ok_or_else(|| LayoutError::new(format!("field index {index} is out of bounds"))),
        MirType::Adt(adt) => match program.adts[adt.0 as usize].kind {
            AdtKind::Struct => program.adts[adt.0 as usize]
                .fields
                .get(index as usize)
                .cloned()
                .ok_or_else(|| LayoutError::new(format!("field index {index} is out of bounds"))),
            AdtKind::Enum => Err(LayoutError::new("enums have no direct fields")),
        },
        _ => Err(LayoutError::new("field access requires a struct or tuple")),
    }
}

/// Offset of the payload area inside an enum.
pub fn enum_payload_offset(program: &MirProgram, adt: AdtId) -> Result<u64, LayoutError> {
    let info = &program.adts[adt.0 as usize];
    if info.kind != AdtKind::Enum {
        return Err(LayoutError::new("payload offset requires an enum"));
    }
    let mut payload_align = 1u64;
    for variant in &info.variants {
        let mut visiting = Vec::new();
        let layout = fields_layout(program, &variant.fields, &mut visiting)?;
        payload_align = payload_align.max(layout.align);
    }
    align_up(DISCRIMINANT_SIZE, payload_align)
}

/// Offset of field `index` of variant `variant`, from the start of the enum.
pub fn variant_field_offset(
    program: &MirProgram,
    adt: AdtId,
    variant: u32,
    index: u32,
) -> Result<u64, LayoutError> {
    let payload = enum_payload_offset(program, adt)?;
    let info = &program.adts[adt.0 as usize];
    let variant_info = info
        .variants
        .get(variant as usize)
        .ok_or_else(|| LayoutError::new(format!("unknown variant index {variant}")))?;
    let field = fields_offset(program, &variant_info.fields, index)?;
    payload
        .checked_add(field)
        .ok_or_else(|| LayoutError::new("enum field offset overflow"))
}

/// The type and byte offset reached by applying `projection` to `base`.
pub fn project_type(
    program: &MirProgram,
    base: &MirType,
    projection: &[Projection],
) -> Result<(MirType, u64), LayoutError> {
    let mut ty = base.clone();
    let mut offset = 0u64;
    let mut variant: Option<u32> = None;
    for projection in projection {
        match projection {
            Projection::Downcast(index) => {
                let MirType::Adt(adt) = &ty else {
                    return Err(LayoutError::new("downcast requires an enum"));
                };
                let info = &program.adts[adt.0 as usize];
                if info.kind != AdtKind::Enum {
                    return Err(LayoutError::new("downcast requires an enum"));
                }
                if *index as usize >= info.variants.len() {
                    return Err(LayoutError::new(format!("unknown variant index {index}")));
                }
                variant = Some(*index);
            }
            Projection::Deref => {
                let MirType::Ref { inner, .. } = &ty else {
                    return Err(LayoutError::new("dereference requires a reference"));
                };
                ty = (**inner).clone();
                variant = None;
            }
            Projection::Field(index) => match &ty {
                MirType::Tuple(elems) => {
                    let field = elems.get(*index as usize).cloned().ok_or_else(|| {
                        LayoutError::new(format!("field index {index} is out of bounds"))
                    })?;
                    offset = offset
                        .checked_add(fields_offset(program, elems, *index)?)
                        .ok_or_else(|| LayoutError::new("field offset overflow"))?;
                    ty = field;
                    variant = None;
                }
                MirType::Adt(adt) => {
                    let info = &program.adts[adt.0 as usize];
                    match info.kind {
                        AdtKind::Struct => {
                            let field =
                                info.fields.get(*index as usize).cloned().ok_or_else(|| {
                                    LayoutError::new(format!(
                                        "field index {index} is out of bounds"
                                    ))
                                })?;
                            offset = offset
                                .checked_add(fields_offset(program, &info.fields, *index)?)
                                .ok_or_else(|| LayoutError::new("field offset overflow"))?;
                            ty = field;
                            variant = None;
                        }
                        AdtKind::Enum => {
                            let Some(variant_index) = variant else {
                                return Err(LayoutError::new(
                                    "enum field access requires a downcast",
                                ));
                            };
                            let variant_info = &info.variants[variant_index as usize];
                            let field = variant_info
                                .fields
                                .get(*index as usize)
                                .cloned()
                                .ok_or_else(|| {
                                    LayoutError::new(format!(
                                        "field index {index} is out of bounds"
                                    ))
                                })?;
                            offset = offset
                                .checked_add(variant_field_offset(
                                    program,
                                    *adt,
                                    variant_index,
                                    *index,
                                )?)
                                .ok_or_else(|| LayoutError::new("field offset overflow"))?;
                            ty = field;
                            variant = None;
                        }
                    }
                }
                _ => return Err(LayoutError::new("field access requires an aggregate type")),
            },
        }
    }
    Ok((ty, offset))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{AdtInfo, VariantInfo};

    fn empty_program(adts: Vec<AdtInfo>) -> MirProgram {
        MirProgram {
            functions: Vec::new(),
            adts,
            entry: None,
        }
    }

    fn adt_struct(name: &str, fields: Vec<MirType>) -> AdtInfo {
        AdtInfo {
            name: name.to_string(),
            kind: AdtKind::Struct,
            fields,
            variants: Vec::new(),
        }
    }

    fn adt_enum(name: &str, variants: Vec<VariantInfo>) -> AdtInfo {
        AdtInfo {
            name: name.to_string(),
            kind: AdtKind::Enum,
            fields: Vec::new(),
            variants,
        }
    }

    fn variant(name: &str, fields: Vec<MirType>) -> VariantInfo {
        VariantInfo {
            name: name.to_string(),
            fields,
        }
    }

    #[test]
    fn struct_layout_has_padding() {
        let program = empty_program(vec![adt_struct(
            "S",
            vec![MirType::Bool, MirType::Int, MirType::Bool],
        )]);
        let ty = MirType::Adt(AdtId(0));
        assert_eq!(
            layout_of(&program, &ty).unwrap(),
            Layout { size: 24, align: 8 }
        );
        assert_eq!(field_offset(&program, &ty, 0).unwrap(), 0);
        assert_eq!(field_offset(&program, &ty, 1).unwrap(), 8);
        assert_eq!(field_offset(&program, &ty, 2).unwrap(), 16);
    }

    #[test]
    fn empty_struct_is_zero_sized() {
        let program = empty_program(vec![adt_struct("E", vec![])]);
        assert_eq!(
            layout_of(&program, &MirType::Adt(AdtId(0))).unwrap(),
            Layout { size: 0, align: 1 }
        );
    }

    #[test]
    fn nested_struct_layout() {
        let program = empty_program(vec![
            adt_struct("Inner", vec![MirType::Bool, MirType::Int]),
            adt_struct("Outer", vec![MirType::Int, MirType::Adt(AdtId(0))]),
        ]);
        let outer = MirType::Adt(AdtId(1));
        assert_eq!(
            layout_of(&program, &outer).unwrap(),
            Layout { size: 24, align: 8 }
        );
        assert_eq!(field_offset(&program, &outer, 1).unwrap(), 8);
    }

    #[test]
    fn enum_layout() {
        let program = empty_program(vec![adt_enum(
            "E",
            vec![variant("A", vec![]), variant("B", vec![MirType::Int])],
        )]);
        let ty = MirType::Adt(AdtId(0));
        assert_eq!(
            layout_of(&program, &ty).unwrap(),
            Layout { size: 16, align: 8 }
        );
        assert_eq!(enum_payload_offset(&program, AdtId(0)).unwrap(), 8);
        assert_eq!(variant_field_offset(&program, AdtId(0), 1, 0).unwrap(), 8);
    }

    #[test]
    fn enum_payload_alignment_from_small_fields() {
        let program = empty_program(vec![adt_enum(
            "E",
            vec![
                variant("A", vec![MirType::Bool]),
                variant("B", vec![MirType::Bool]),
            ],
        )]);
        // payload align 1 -> payload at 4, size align_up(5, 4) = 8
        assert_eq!(
            layout_of(&program, &MirType::Adt(AdtId(0))).unwrap(),
            Layout { size: 8, align: 4 }
        );
        assert_eq!(enum_payload_offset(&program, AdtId(0)).unwrap(), 4);
    }

    #[test]
    fn recursive_types_are_rejected() {
        let program = empty_program(vec![adt_struct("S", vec![MirType::Adt(AdtId(0))])]);
        let error = layout_of(&program, &MirType::Adt(AdtId(0))).unwrap_err();
        assert!(error.message.contains("recursive"), "{error}");
    }

    #[test]
    fn reference_breaks_recursion() {
        let program = empty_program(vec![adt_struct(
            "Node",
            vec![
                MirType::Int,
                MirType::Ref {
                    mutable: false,
                    inner: Box::new(MirType::Adt(AdtId(0))),
                },
            ],
        )]);
        assert_eq!(
            layout_of(&program, &MirType::Adt(AdtId(0))).unwrap(),
            Layout { size: 16, align: 8 }
        );
    }

    #[test]
    fn text_is_a_pointer() {
        let program = empty_program(Vec::new());
        assert_eq!(
            layout_of(&program, &MirType::Text).unwrap(),
            Layout {
                size: POINTER_SIZE,
                align: POINTER_SIZE
            }
        );
    }

    #[test]
    fn project_type_tracks_offsets_and_downcasts() {
        let program = empty_program(vec![adt_enum(
            "E",
            vec![
                variant("A", vec![MirType::Bool]),
                variant("B", vec![MirType::Int, MirType::Bool]),
            ],
        )]);
        let ty = MirType::Adt(AdtId(0));
        let (projected, offset) = project_type(
            &program,
            &ty,
            &[Projection::Downcast(1), Projection::Field(1)],
        )
        .unwrap();
        assert_eq!(projected, MirType::Bool);
        // payload at 8, variant field 1 at 8
        assert_eq!(offset, 16);
    }
}
