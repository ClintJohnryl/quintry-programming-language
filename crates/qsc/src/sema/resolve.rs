//! Name resolution: module loading, scopes, definitions and imports.
//!
//! # Model
//!
//! - Every `.q` file is a module; module 0 is the entry file. `mod x;` loads
//!   `x.q` next to the declaring file.
//! - Names are resolved lexically: the current module first, then its parent,
//!   and so on. This gives submodules access to their ancestors' names.
//! - Each module has a type namespace (types, modules), a value namespace
//!   (functions, consts, variants), and a separate proof namespace
//!   (theorems).
//! - Within one module a name may not exist in both the type and value
//!   namespaces; this keeps `use` imports unambiguous.
//! - Everything is public in v0.1; there are no visibility modifiers yet.
//! - A path like `geometry::area` walks modules; `Color::Red` walks into an
//!   enum's variants.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use crate::ast::{self, Item, Program};
use crate::diag::{LineIndex, Span};
use crate::hir::{DefId, DefKind, HirImport, ModuleId, ParamId};
use crate::lexer::lex;
use crate::parser::parse;

use super::{SemaDiagnostic, SourceProvider};

// ---------------------------------------------------------------------------
// Tables
// ---------------------------------------------------------------------------

/// A binding in a module namespace.
#[derive(Clone, Copy, Debug)]
pub enum NsEntry {
    Module(ModuleId),
    Def(DefId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ns {
    Type,
    Value,
    Proof,
}

#[derive(Clone, Debug)]
pub struct ModuleData {
    pub id: ModuleId,
    pub name: String,
    pub path: PathBuf,
    pub decl_span: Span,
    pub parent: Option<ModuleId>,
    pub children: Vec<ModuleId>,
    pub source: String,
    pub program: Program,
    pub type_ns: HashMap<String, NsEntry>,
    pub value_ns: HashMap<String, NsEntry>,
    pub proof_ns: HashMap<String, DefId>,
    pub imports: Vec<HirImport>,
    /// Parallel to `program.items`; `Some` for declaration items.
    pub item_defs: Vec<Option<DefId>>,
}

#[derive(Clone, Debug)]
pub struct DefData {
    pub id: DefId,
    pub name: String,
    pub kind: DefKind,
    pub span: Span,
    pub module: ModuleId,
    /// Index into the declaring module's AST items.
    pub item_index: usize,
    /// For variants: index into the enum's variants.
    pub variant_index: Option<usize>,
    /// For enums: its variants in declaration order.
    pub variant_defs: Vec<DefId>,
    /// Generic parameters of this declaration (for variants: its enum's).
    pub generic_params: Vec<ParamId>,
}

#[derive(Clone, Debug)]
pub struct Resolution {
    /// Indexed by [`ModuleId`]; module 0 is the entry module.
    pub modules: Vec<ModuleData>,
    /// Indexed by [`DefId`].
    pub defs: Vec<DefData>,
}

impl Resolution {
    pub fn module(&self, id: ModuleId) -> &ModuleData {
        &self.modules[id.0 as usize]
    }

    pub fn def(&self, id: DefId) -> &DefData {
        &self.defs[id.0 as usize]
    }

    pub fn source(&self, id: ModuleId) -> &str {
        &self.modules[id.0 as usize].source
    }

    pub fn resolve_path(
        &self,
        start: ModuleId,
        path: &ast::Path,
        mode: PathMode,
    ) -> Result<PathTarget, PathError> {
        resolve_path_in(&self.modules, &self.defs, start, path, mode)
    }
}

// ---------------------------------------------------------------------------
// Path resolution (shared by the import pass and the type checker)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathMode {
    Value,
    Type,
    Import,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathTarget {
    Module(ModuleId),
    Def(DefId),
}

#[derive(Clone, Debug)]
pub struct PathError {
    pub span: Span,
    pub message: String,
}

impl PathError {
    fn new(span: Span, message: impl Into<String>) -> Self {
        PathError {
            span,
            message: message.into(),
        }
    }
}

fn lookup_lexical(
    modules: &[ModuleData],
    start: ModuleId,
    name: &str,
    mode: PathMode,
) -> Option<PathTarget> {
    let mut current = Some(start);
    while let Some(module_id) = current {
        let data = &modules[module_id.0 as usize];
        let value = data.value_ns.get(name);
        let ty = data.type_ns.get(name);
        let found = match mode {
            PathMode::Value => value.or(ty),
            PathMode::Type | PathMode::Import => ty.or(value),
        };
        if let Some(entry) = found {
            return Some(match entry {
                NsEntry::Module(module) => PathTarget::Module(*module),
                NsEntry::Def(def) => PathTarget::Def(*def),
            });
        }
        current = data.parent;
    }
    None
}

pub fn resolve_path_in(
    modules: &[ModuleData],
    defs: &[DefData],
    start: ModuleId,
    path: &ast::Path,
    mode: PathMode,
) -> Result<PathTarget, PathError> {
    let Some(first) = path.segments.first() else {
        return Err(PathError::new(Span::default(), "empty path"));
    };
    let mut current = lookup_lexical(modules, start, &first.name, mode).ok_or_else(|| {
        PathError::new(
            first.span,
            format!("cannot find `{}` in this scope", first.name),
        )
    })?;

    for segment in &path.segments[1..] {
        current = match current {
            PathTarget::Module(module) => {
                let data = &modules[module.0 as usize];
                let entry = data
                    .type_ns
                    .get(&segment.name)
                    .or_else(|| data.value_ns.get(&segment.name));
                match entry {
                    Some(NsEntry::Module(child)) => PathTarget::Module(*child),
                    Some(NsEntry::Def(def)) => PathTarget::Def(*def),
                    None => {
                        return Err(PathError::new(
                            segment.span,
                            format!("cannot find `{}` in module `{}`", segment.name, data.name),
                        ));
                    }
                }
            }
            PathTarget::Def(def) => {
                let data = &defs[def.0 as usize];
                if matches!(data.kind, DefKind::Enum) {
                    match data
                        .variant_defs
                        .iter()
                        .copied()
                        .find(|variant| defs[variant.0 as usize].name == segment.name)
                    {
                        Some(variant) => PathTarget::Def(variant),
                        None => {
                            return Err(PathError::new(
                                segment.span,
                                format!("enum `{}` has no variant `{}`", data.name, segment.name),
                            ));
                        }
                    }
                } else {
                    return Err(PathError::new(
                        segment.span,
                        format!("`{}` is not a module or enum", data.name),
                    ));
                }
            }
        };
    }

    match (mode, current) {
        (PathMode::Import, PathTarget::Def(_)) => Ok(current),
        (PathMode::Import, PathTarget::Module(module)) => Err(PathError::new(
            path.span,
            format!("cannot import module `{}`", modules[module.0 as usize].name),
        )),
        (PathMode::Value, PathTarget::Module(module)) => Err(PathError::new(
            path.span,
            format!(
                "expected a value, found module `{}`",
                modules[module.0 as usize].name
            ),
        )),
        (PathMode::Value, PathTarget::Def(def)) => match defs[def.0 as usize].kind {
            DefKind::Fn | DefKind::Const | DefKind::Variant(_) => Ok(current),
            _ => Err(PathError::new(
                path.span,
                format!(
                    "expected a value, found type `{}`",
                    defs[def.0 as usize].name
                ),
            )),
        },
        (PathMode::Type, PathTarget::Module(module)) => Err(PathError::new(
            path.span,
            format!(
                "expected a type, found module `{}`",
                modules[module.0 as usize].name
            ),
        )),
        (PathMode::Type, PathTarget::Def(def)) => match defs[def.0 as usize].kind {
            DefKind::Struct | DefKind::Enum | DefKind::TypeAlias => Ok(current),
            _ => Err(PathError::new(
                path.span,
                format!(
                    "expected a type, found value `{}`",
                    defs[def.0 as usize].name
                ),
            )),
        },
    }
}

// ---------------------------------------------------------------------------
// Resolution driver
// ---------------------------------------------------------------------------

pub struct ResolveOutput {
    pub resolution: Resolution,
    pub diagnostics: Vec<SemaDiagnostic>,
}

pub fn resolve(entry_path: &Path, provider: &mut dyn SourceProvider) -> ResolveOutput {
    let mut resolver = Resolver {
        provider,
        modules: Vec::new(),
        defs: Vec::new(),
        loaded: HashMap::new(),
        loading: Vec::new(),
        diagnostics: Vec::new(),
        next_param: 0,
    };
    resolver.run(entry_path);
    let resolution = Resolution {
        modules: resolver.modules,
        defs: resolver.defs,
    };
    ResolveOutput {
        resolution,
        diagnostics: resolver.diagnostics,
    }
}

struct Resolver<'a> {
    provider: &'a mut dyn SourceProvider,
    modules: Vec<ModuleData>,
    defs: Vec<DefData>,
    loaded: HashMap<PathBuf, ModuleId>,
    loading: Vec<PathBuf>,
    diagnostics: Vec<SemaDiagnostic>,
    next_param: u32,
}

impl Resolver<'_> {
    fn run(&mut self, entry_path: &Path) {
        let name = entry_path
            .file_stem()
            .and_then(|stem| stem.to_str())
            .unwrap_or("main")
            .to_string();
        self.load_module(entry_path.to_path_buf(), name, None, Span::default());
        self.resolve_imports();
    }

    fn error(
        &mut self,
        module: ModuleId,
        code: &'static str,
        span: Span,
        message: impl Into<String>,
    ) {
        self.diagnostics.push(SemaDiagnostic {
            module,
            diag: crate::diag::Diag::error(code, span, message),
        });
    }

    fn push_module(
        &mut self,
        path: PathBuf,
        name: String,
        parent: Option<ModuleId>,
        source: String,
        decl_span: Span,
    ) -> ModuleId {
        let id = ModuleId(self.modules.len() as u32);
        self.modules.push(ModuleData {
            id,
            name,
            path,
            decl_span,
            parent,
            children: Vec::new(),
            source,
            program: Program { items: Vec::new() },
            type_ns: HashMap::new(),
            value_ns: HashMap::new(),
            proof_ns: HashMap::new(),
            imports: Vec::new(),
            item_defs: Vec::new(),
        });
        id
    }

    fn location(&self, module: ModuleId, span: Span) -> String {
        let source = &self.modules[module.0 as usize].source;
        let index = LineIndex::new(source);
        index.render_span(source, span)
    }

    fn load_module(
        &mut self,
        path: PathBuf,
        name: String,
        parent: Option<ModuleId>,
        decl_span: Span,
    ) -> ModuleId {
        // Module cycles.
        if self.loading.iter().any(|loading| loading == &path) {
            let id = self.push_module(path.clone(), name, parent, String::new(), decl_span);
            let report = parent.unwrap_or(id);
            self.error(
                report,
                "E0303",
                decl_span,
                format!("module cycle detected while loading `{}`", path.display()),
            );
            return id;
        }
        // The same file loaded twice under different modules.
        if let Some(existing) = self.loaded.get(&path).copied() {
            let existing_name = self.modules[existing.0 as usize].name.clone();
            let report = parent.unwrap_or(existing);
            self.error(
                report,
                "E0302",
                decl_span,
                format!(
                    "module file `{}` is already loaded as module `{existing_name}`",
                    path.display()
                ),
            );
            return existing;
        }
        // File access.
        let source = match self.provider.read(&path) {
            Ok(source) => source,
            Err(message) => {
                let id =
                    self.push_module(path.clone(), name.clone(), parent, String::new(), decl_span);
                let report = parent.unwrap_or(id);
                self.error(
                    report,
                    "E0301",
                    decl_span,
                    format!("cannot load module `{name}`: {message}"),
                );
                return id;
            }
        };

        let id = self.push_module(path.clone(), name, parent, source.clone(), decl_span);
        self.loaded.insert(path.clone(), id);
        self.loading.push(path.clone());

        let lexed = lex(&source);
        for diag in lexed.diagnostics {
            self.diagnostics.push(SemaDiagnostic { module: id, diag });
        }
        let parsed = parse(&source, &lexed.tokens);
        for diag in parsed.diagnostics {
            self.diagnostics.push(SemaDiagnostic { module: id, diag });
        }

        let program = parsed.program;
        let mut item_defs: Vec<Option<DefId>> = Vec::with_capacity(program.items.len());
        for (index, item) in program.items.iter().enumerate() {
            item_defs.push(self.register_item(id, index, item));
        }
        self.modules[id.0 as usize].item_defs = item_defs;
        self.modules[id.0 as usize].program = program;

        self.loading.pop();
        id
    }

    fn register_item(&mut self, module: ModuleId, index: usize, item: &Item) -> Option<DefId> {
        match item {
            Item::Mod(decl) => {
                let parent_path = self.modules[module.0 as usize].path.clone();
                let child_path = parent_path
                    .parent()
                    .unwrap_or(Path::new(""))
                    .join(format!("{}.q", decl.name.name));
                let child =
                    self.load_module(child_path, decl.name.name.clone(), Some(module), decl.span);
                if !self.modules[module.0 as usize].children.contains(&child) {
                    self.modules[module.0 as usize].children.push(child);
                }
                self.declare(
                    module,
                    &decl.name.name,
                    NsEntry::Module(child),
                    decl.name.span,
                    Ns::Type,
                );
                None
            }
            Item::Use(_) => None, // resolved in a later pass
            Item::Fn(decl) => {
                let def =
                    self.new_def(module, &decl.name.name, DefKind::Fn, decl.span, index, None);
                self.assign_params(def, &decl.generics);
                self.declare(
                    module,
                    &decl.name.name,
                    NsEntry::Def(def),
                    decl.name.span,
                    Ns::Value,
                );
                Some(def)
            }
            Item::Const(decl) => {
                let def = self.new_def(
                    module,
                    &decl.name.name,
                    DefKind::Const,
                    decl.span,
                    index,
                    None,
                );
                self.declare(
                    module,
                    &decl.name.name,
                    NsEntry::Def(def),
                    decl.name.span,
                    Ns::Value,
                );
                Some(def)
            }
            Item::Struct(decl) => {
                let def = self.new_def(
                    module,
                    &decl.name.name,
                    DefKind::Struct,
                    decl.span,
                    index,
                    None,
                );
                self.assign_params(def, &decl.generics);
                self.declare(
                    module,
                    &decl.name.name,
                    NsEntry::Def(def),
                    decl.name.span,
                    Ns::Type,
                );
                Some(def)
            }
            Item::Enum(decl) => {
                let def = self.new_def(
                    module,
                    &decl.name.name,
                    DefKind::Enum,
                    decl.span,
                    index,
                    None,
                );
                let mut variants = Vec::new();
                for (variant_index, variant) in decl.variants.iter().enumerate() {
                    variants.push(self.new_def(
                        module,
                        &variant.name.name,
                        DefKind::Variant(def),
                        variant.span,
                        index,
                        Some(variant_index),
                    ));
                }
                self.defs[def.0 as usize].variant_defs = variants;
                let param_ids = self.assign_params(def, &decl.generics);
                for variant in self.defs[def.0 as usize].variant_defs.clone() {
                    self.defs[variant.0 as usize].generic_params = param_ids.clone();
                }
                self.declare(
                    module,
                    &decl.name.name,
                    NsEntry::Def(def),
                    decl.name.span,
                    Ns::Type,
                );
                Some(def)
            }
            Item::TypeAlias(decl) => {
                let def = self.new_def(
                    module,
                    &decl.name.name,
                    DefKind::TypeAlias,
                    decl.span,
                    index,
                    None,
                );
                self.assign_params(def, &decl.generics);
                self.declare(
                    module,
                    &decl.name.name,
                    NsEntry::Def(def),
                    decl.name.span,
                    Ns::Type,
                );
                Some(def)
            }
            Item::Theorem(decl) => {
                let def = self.new_def(
                    module,
                    &decl.name.name,
                    DefKind::Theorem,
                    decl.span,
                    index,
                    None,
                );
                self.declare(
                    module,
                    &decl.name.name,
                    NsEntry::Def(def),
                    decl.name.span,
                    Ns::Proof,
                );
                Some(def)
            }
        }
    }

    /// Assigns stable generic-parameter ids to a declaration.
    fn assign_params(&mut self, def: DefId, generics: &[ast::Ident]) -> Vec<ParamId> {
        let mut ids = Vec::with_capacity(generics.len());
        for _ in generics {
            ids.push(ParamId(self.next_param));
            self.next_param += 1;
        }
        self.defs[def.0 as usize].generic_params = ids.clone();
        ids
    }

    fn new_def(
        &mut self,
        module: ModuleId,
        name: &str,
        kind: DefKind,
        span: Span,
        item_index: usize,
        variant_index: Option<usize>,
    ) -> DefId {
        let id = DefId(self.defs.len() as u32);
        self.defs.push(DefData {
            id,
            name: name.to_string(),
            kind,
            span,
            module,
            item_index,
            variant_index,
            variant_defs: Vec::new(),
            generic_params: Vec::new(),
        });
        id
    }

    fn declare(
        &mut self,
        module: ModuleId,
        name: &str,
        entry: NsEntry,
        span: Span,
        ns: Ns,
    ) -> bool {
        if is_reserved_type_name(name) {
            self.error(
                module,
                "E0302",
                span,
                format!("the name `{name}` is reserved for a builtin type"),
            );
            return false;
        }

        let data = &self.modules[module.0 as usize];
        let existing: Option<Span> = match ns {
            Ns::Type => data
                .type_ns
                .get(name)
                .map(|entry| self.entry_span(*entry))
                .or_else(|| data.value_ns.get(name).map(|entry| self.entry_span(*entry))),
            Ns::Value => data
                .value_ns
                .get(name)
                .map(|entry| self.entry_span(*entry))
                .or_else(|| data.type_ns.get(name).map(|entry| self.entry_span(*entry))),
            Ns::Proof => data
                .proof_ns
                .get(name)
                .map(|def| self.defs[def.0 as usize].span),
        };
        if let Some(previous) = existing {
            let location = self.location(module, previous);
            let diag = crate::diag::Diag::error(
                "E0302",
                span,
                format!("the name `{name}` is defined multiple times in this module"),
            )
            .with_note(format!("previous definition at {location}"));
            self.diagnostics.push(SemaDiagnostic { module, diag });
            return false;
        }

        let data = &mut self.modules[module.0 as usize];
        match ns {
            Ns::Type => {
                data.type_ns.insert(name.to_string(), entry);
            }
            Ns::Value => {
                data.value_ns.insert(name.to_string(), entry);
            }
            Ns::Proof => {
                if let NsEntry::Def(def) = entry {
                    data.proof_ns.insert(name.to_string(), def);
                }
            }
        }
        true
    }

    fn entry_span(&self, entry: NsEntry) -> Span {
        match entry {
            NsEntry::Module(module) => self.modules[module.0 as usize].decl_span,
            NsEntry::Def(def) => self.defs[def.0 as usize].span,
        }
    }

    fn resolve_imports(&mut self) {
        let imports: Vec<(ModuleId, ast::UseDecl)> = self
            .modules
            .iter()
            .flat_map(|module| {
                module
                    .program
                    .items
                    .iter()
                    .filter_map(move |item| match item {
                        Item::Use(decl) => Some((module.id, decl.clone())),
                        _ => None,
                    })
            })
            .collect();

        for (module, decl) in imports {
            if !decl.path.generic_args.is_empty() {
                self.error(
                    module,
                    "E0703",
                    decl.path.span,
                    "generic arguments are not allowed in `use` declarations",
                );
                continue;
            }
            match resolve_path_in(
                &self.modules,
                &self.defs,
                module,
                &decl.path,
                PathMode::Import,
            ) {
                Ok(PathTarget::Def(def)) => {
                    let name = self.defs[def.0 as usize].name.clone();
                    let ns = match self.defs[def.0 as usize].kind {
                        DefKind::Struct | DefKind::Enum | DefKind::TypeAlias => Ns::Type,
                        DefKind::Fn | DefKind::Const | DefKind::Variant(_) => Ns::Value,
                        DefKind::Theorem => Ns::Proof,
                    };
                    if self.declare(module, &name, NsEntry::Def(def), decl.span, ns) {
                        self.modules[module.0 as usize].imports.push(HirImport {
                            name,
                            def,
                            span: decl.span,
                        });
                    }
                }
                Ok(PathTarget::Module(_)) => {
                    // resolve_path_in already rejects this for Import mode.
                    unreachable!("imports cannot target modules");
                }
                Err(error) => self.error(module, "E0301", error.span, error.message),
            }
        }
    }
}

pub fn is_reserved_type_name(name: &str) -> bool {
    matches!(name, "Int" | "Bool" | "Unit" | "Never" | "Text")
}
