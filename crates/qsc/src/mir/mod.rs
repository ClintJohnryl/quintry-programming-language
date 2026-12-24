//! Mid-level intermediate representation (MIR).
//!
//! MIR is the executable semantic representation of Quintry: a control-flow
//! graph of basic blocks over explicit locals and places. It is produced from
//! HIR by [`lower`], checked by [`validate`], and executed by [`interp`].
//!
//! Design notes:
//! - Local `_0` is the return place; parameters are `_1.._n` (rustc-style).
//! - Block `0` is the entry block of every function.
//! - Moves and copies are distinguished for future borrow checking; the M4
//!   interpreter treats both as reads (ownership is a later milestone).
//! - Calls are statements with a destination in M4. They may become
//!   terminators when unwinding/effects exist.
//! - Every block has exactly one terminator.

pub mod interp;
pub mod layout;
pub mod lower;
pub mod ownership;
pub mod validate;

use std::fmt::Write as _;

use crate::diag::Span;

// ---------------------------------------------------------------------------
// Identifiers and types
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct FnId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct BlockId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct LocalId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct AdtId(pub u32);

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum MirType {
    Int,
    Bool,
    Text,
    Unit,
    Never,
    Tuple(Vec<MirType>),
    Fn {
        params: Vec<MirType>,
        ret: Box<MirType>,
    },
    Ref {
        mutable: bool,
        inner: Box<MirType>,
    },
    /// Nominal type; see [`MirProgram::adts`].
    Adt(AdtId),
    /// Recovery type from an earlier error.
    Error,
}

impl MirType {
    pub fn is_error(&self) -> bool {
        matches!(self, MirType::Error)
    }

    pub fn fn_type(params: Vec<MirType>, ret: MirType) -> MirType {
        MirType::Fn {
            params,
            ret: Box::new(ret),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AdtKind {
    Struct,
    Enum,
}

#[derive(Clone, Debug)]
pub struct AdtInfo {
    pub name: String,
    pub kind: AdtKind,
    /// Fields of a struct, in declaration order.
    pub fields: Vec<MirType>,
    /// Variants of an enum, in declaration order.
    pub variants: Vec<VariantInfo>,
}

#[derive(Clone, Debug)]
pub struct VariantInfo {
    pub name: String,
    pub fields: Vec<MirType>,
}

// ---------------------------------------------------------------------------
// MIR structure
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct MirProgram {
    pub functions: Vec<MirFn>,
    pub adts: Vec<AdtInfo>,
    /// The `main` function of the entry module, when it exists.
    pub entry: Option<FnId>,
}

#[derive(Clone, Debug)]
pub struct MirFn {
    pub name: String,
    /// Source file this function came from, used for runtime diagnostics.
    pub file: String,
    /// Parameter locals in declaration order (subset of `locals`).
    pub params: Vec<LocalId>,
    /// All locals; parameters are not necessarily contiguous but are listed
    /// in `params`. Local 0 is the return place.
    pub locals: Vec<LocalDecl>,
    pub blocks: Vec<BasicBlock>,
    pub ret_ty: MirType,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct LocalDecl {
    pub name: String,
    pub ty: MirType,
    pub mutable: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct BasicBlock {
    pub statements: Vec<Statement>,
    pub terminator: Terminator,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Statement {
    pub kind: StatementKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StatementKind {
    Assign(Place, Rvalue),
    /// Writes a printable scalar to standard output; `newline` selects
    /// `println` over `print`.
    Print {
        value: Operand,
        newline: bool,
    },
}

#[derive(Clone, Debug)]
pub struct Terminator {
    pub kind: TerminatorKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TerminatorKind {
    Return(Option<Operand>),
    Goto(BlockId),
    Branch {
        cond: Operand,
        then_block: BlockId,
        else_block: BlockId,
    },
    /// Structural dead end. The validator rejects it when statically
    /// reachable (it usually means lowering left a hole).
    Unreachable,
    /// Intentional defensive failure (for example the impossible fallback of
    /// an exhaustive `match`). Statically reachable is fine; execution would
    /// be a runtime error.
    Trap,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Place {
    pub local: LocalId,
    pub projection: Vec<Projection>,
}

impl Place {
    pub fn local(local: LocalId) -> Place {
        Place {
            local,
            projection: Vec::new(),
        }
    }

    pub fn field(local: LocalId, index: u32) -> Place {
        Place {
            local,
            projection: vec![Projection::Field(index)],
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Projection {
    /// Tuple element or struct field.
    Field(u32),
    /// Enum variant downcast: must precede projections into that variant's
    /// payload. Does not change the nominal type.
    Downcast(u32),
    /// Dereference a reference place.
    Deref,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Const(ConstValue),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ConstValue {
    Int(i64),
    Bool(bool),
    Text(String),
    Unit,
    Fn(FnId),
}

#[derive(Clone, Debug)]
pub enum Rvalue {
    Use(Operand),
    Binary(BinOp, Operand, Operand),
    Unary(UnOp, Operand),
    Aggregate(AggregateKind, Vec<Operand>),
    Call {
        callee: Operand,
        args: Vec<Operand>,
    },
    /// Borrows a place: `&place` or `&mut place`.
    Ref {
        mutable: bool,
        place: Place,
    },
    /// Variant index of an enum place, as `Int`.
    Discriminant(Place),
    /// One line from standard input, as `Text`.
    Input,
    /// Renders an `Int`/`Bool`/`Text` operand as `Text`.
    ToText(Operand),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AggregateKind {
    Tuple,
    Struct { adt: AdtId },
    Enum { adt: AdtId, variant: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnOp {
    Neg,
    Not,
}

impl UnOp {
    pub fn symbol(self) -> &'static str {
        match self {
            UnOp::Neg => "-",
            UnOp::Not => "!",
        }
    }
}

// ---------------------------------------------------------------------------
// Stable textual rendering
// ---------------------------------------------------------------------------

impl MirProgram {
    /// Deterministic textual MIR used by the CLI and golden tests.
    pub fn text(&self) -> String {
        let mut out = String::new();
        for (index, adt) in self.adts.iter().enumerate() {
            let _ = writeln!(
                out,
                "adt {index} {} {} {{",
                match adt.kind {
                    AdtKind::Struct => "struct",
                    AdtKind::Enum => "enum",
                },
                adt.name
            );
            match adt.kind {
                AdtKind::Struct => {
                    for (field, ty) in adt.fields.iter().enumerate() {
                        let _ = writeln!(out, "    field {field}: {};", self.type_text(ty));
                    }
                }
                AdtKind::Enum => {
                    for (variant, info) in adt.variants.iter().enumerate() {
                        let fields = info
                            .fields
                            .iter()
                            .map(|ty| self.type_text(ty))
                            .collect::<Vec<_>>()
                            .join(", ");
                        if fields.is_empty() {
                            let _ = writeln!(out, "    variant {variant} {};", info.name);
                        } else {
                            let _ = writeln!(out, "    variant {variant} {}({fields});", info.name);
                        }
                    }
                }
            }
            out.push_str("}\n");
        }
        for (index, function) in self.functions.iter().enumerate() {
            if !out.is_empty() {
                out.push('\n');
            }
            self.write_fn(&mut out, FnId(index as u32), function);
        }
        out
    }

    fn write_fn(&self, out: &mut String, id: FnId, function: &MirFn) {
        let params = function
            .params
            .iter()
            .map(|param| {
                format!(
                    "_{}: {}",
                    param.0,
                    self.type_text(&function.locals[param.0 as usize].ty)
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "fn {} {}({params}) -> {} {{",
            id.0,
            function.name,
            self.type_text(&function.ret_ty)
        );
        for (index, local) in function.locals.iter().enumerate() {
            let _ = write!(out, "    let _{index}: {};", self.type_text(&local.ty));
            if !local.name.is_empty() {
                let _ = write!(out, " // {}", local.name);
            }
            out.push('\n');
        }
        for (index, block) in function.blocks.iter().enumerate() {
            let _ = writeln!(out, "\n    block {index} {{");
            for statement in &block.statements {
                let _ = writeln!(out, "        {}", self.statement_text(statement));
            }
            let _ = writeln!(out, "        {}", self.terminator_text(&block.terminator));
            out.push_str("    }\n");
        }
        out.push_str("}\n");
    }

    pub fn type_text(&self, ty: &MirType) -> String {
        match ty {
            MirType::Int => "Int".into(),
            MirType::Bool => "Bool".into(),
            MirType::Text => "Text".into(),
            MirType::Unit => "Unit".into(),
            MirType::Never => "Never".into(),
            MirType::Tuple(elems) => format!(
                "({})",
                elems
                    .iter()
                    .map(|elem| self.type_text(elem))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            MirType::Fn { params, ret } => format!(
                "fn({}) -> {}",
                params
                    .iter()
                    .map(|param| self.type_text(param))
                    .collect::<Vec<_>>()
                    .join(", "),
                self.type_text(ret)
            ),
            MirType::Ref { mutable, inner } => {
                if *mutable {
                    format!("&mut {}", self.type_text(inner))
                } else {
                    format!("&{}", self.type_text(inner))
                }
            }
            MirType::Adt(adt) => self.adts[adt.0 as usize].name.clone(),
            MirType::Error => "<error>".into(),
        }
    }

    pub fn place_text(&self, place: &Place) -> String {
        let mut out = format!("_{}", place.local.0);
        for projection in &place.projection {
            match projection {
                Projection::Field(index) => {
                    let _ = write!(out, ".{index}");
                }
                Projection::Downcast(index) => {
                    let _ = write!(out, "#{index}");
                }
                Projection::Deref => {
                    let _ = write!(out, ".*");
                }
            }
        }
        out
    }

    pub fn operand_text(&self, operand: &Operand) -> String {
        match operand {
            Operand::Copy(place) => format!("copy {}", self.place_text(place)),
            Operand::Move(place) => format!("move {}", self.place_text(place)),
            Operand::Const(value) => match value {
                ConstValue::Int(value) => format!("const {value}"),
                ConstValue::Bool(value) => format!("const {value}"),
                ConstValue::Text(value) => format!("const {value:?}"),
                ConstValue::Unit => "const ()".into(),
                ConstValue::Fn(id) => format!("const fn {}", id.0),
            },
        }
    }

    pub fn statement_text(&self, statement: &Statement) -> String {
        match &statement.kind {
            StatementKind::Print { value, newline } => format!(
                "{}{}",
                if *newline { "println " } else { "print " },
                self.operand_text(value)
            ),
            StatementKind::Assign(place, rvalue) => {
                let value = match rvalue {
                    Rvalue::Use(operand) => self.operand_text(operand),
                    Rvalue::Binary(op, lhs, rhs) => format!(
                        "{} {} {}",
                        self.operand_text(lhs),
                        op.symbol(),
                        self.operand_text(rhs)
                    ),
                    Rvalue::Unary(op, operand) => {
                        format!("{}{}", op.symbol(), self.operand_text(operand))
                    }
                    Rvalue::Aggregate(kind, operands) => {
                        let operands = operands
                            .iter()
                            .map(|operand| self.operand_text(operand))
                            .collect::<Vec<_>>()
                            .join(", ");
                        match kind {
                            AggregateKind::Tuple => format!("({operands})"),
                            AggregateKind::Struct { adt } => {
                                format!("{}{{{operands}}}", self.adts[adt.0 as usize].name)
                            }
                            AggregateKind::Enum { adt, variant } => {
                                let name = &self.adts[adt.0 as usize].name;
                                if operands.is_empty() {
                                    format!("{name}::{variant}")
                                } else {
                                    format!("{name}::{variant}({operands})")
                                }
                            }
                        }
                    }
                    Rvalue::Call { callee, args } => {
                        let args = args
                            .iter()
                            .map(|arg| self.operand_text(arg))
                            .collect::<Vec<_>>()
                            .join(", ");
                        format!("call {}({args})", self.operand_text(callee))
                    }
                    Rvalue::Discriminant(place) => {
                        format!("discriminant {}", self.place_text(place))
                    }
                    Rvalue::Input => "input()".to_string(),
                    Rvalue::ToText(operand) => format!("to_string {}", self.operand_text(operand)),
                    Rvalue::Ref { mutable, place } => {
                        let marker = if *mutable { "&mut " } else { "&" };
                        format!("{marker}{}", self.place_text(place))
                    }
                };
                format!("{} = {value};", self.place_text(place))
            }
        }
    }

    pub fn terminator_text(&self, terminator: &Terminator) -> String {
        match &terminator.kind {
            TerminatorKind::Return(None) => "return;".into(),
            TerminatorKind::Return(Some(operand)) => {
                format!("return {};", self.operand_text(operand))
            }
            TerminatorKind::Goto(block) => format!("goto -> block {};", block.0),
            TerminatorKind::Branch {
                cond,
                then_block,
                else_block,
            } => format!(
                "branch {} -> [block {}, block {}];",
                self.operand_text(cond),
                then_block.0,
                else_block.0
            ),
            TerminatorKind::Unreachable => "unreachable;".into(),
            TerminatorKind::Trap => "trap;".into(),
        }
    }
}
