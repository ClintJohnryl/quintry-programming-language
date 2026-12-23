//! Typed high-level intermediate representation (HIR).
//!
//! HIR is the semantically resolved form of a program: every identifier that
//! could be resolved points at a stable [`DefId`] or [`LocalId`], and every
//! expression carries its computed [`Type`]. It is produced by the semantic
//! analysis pipeline (`crate::sema`) and is independent of both the AST and
//! the parser.
//!
//! Generic declarations and `match` expressions are not represented yet; the
//! analyzer rejects them with an explicit diagnostic.

use std::fmt;
use std::fmt::Write as _;

use crate::diag::{LineIndex, Span};

// ---------------------------------------------------------------------------
// Stable identifiers
// ---------------------------------------------------------------------------

/// Index of a module in [`HirProgram::modules`]. Module 0 is the entry module.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct ModuleId(pub u32);

/// Index of an item-level definition in [`HirProgram::defs`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct DefId(pub u32);

/// Function-local identifier (parameters and `let` bindings).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct LocalId(pub u32);

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Type {
    Int,
    Bool,
    Unit,
    Never,
    Text,
    Tuple(Vec<Type>),
    Fn {
        params: Vec<Type>,
        ret: Box<Type>,
    },
    Ref {
        mutable: bool,
        inner: Box<Type>,
    },
    /// Nominal struct or enum type (non-generic in M3).
    Adt(DefId),
    /// Recovery type: unifies with everything without producing diagnostics.
    Error,
}

impl Type {
    pub fn is_error(&self) -> bool {
        matches!(self, Type::Error)
    }

    pub fn fn_type(params: Vec<Type>, ret: Type) -> Type {
        Type::Fn {
            params,
            ret: Box::new(ret),
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Int => f.write_str("Int"),
            Type::Bool => f.write_str("Bool"),
            Type::Unit => f.write_str("Unit"),
            Type::Never => f.write_str("Never"),
            Type::Text => f.write_str("Text"),
            Type::Tuple(elems) => {
                f.write_str("(")?;
                for (i, elem) in elems.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{elem}")?;
                }
                f.write_str(")")
            }
            Type::Fn { params, ret } => {
                f.write_str("fn(")?;
                for (i, param) in params.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{param}")?;
                }
                write!(f, ") -> {ret}")
            }
            Type::Ref { mutable, inner } => {
                if *mutable {
                    write!(f, "&mut {inner}")
                } else {
                    write!(f, "&{inner}")
                }
            }
            Type::Adt(def) => write!(f, "Adt({})", def.0),
            Type::Error => f.write_str("<error>"),
        }
    }
}

// ---------------------------------------------------------------------------
// Definitions and modules
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DefKind {
    Fn,
    Const,
    Struct,
    Enum,
    /// A variant of the enum named by the payload.
    Variant(DefId),
    TypeAlias,
    Theorem,
}

impl DefKind {
    pub fn name(self) -> &'static str {
        match self {
            DefKind::Fn => "Fn",
            DefKind::Const => "Const",
            DefKind::Struct => "Struct",
            DefKind::Enum => "Enum",
            DefKind::Variant(_) => "Variant",
            DefKind::TypeAlias => "TypeAlias",
            DefKind::Theorem => "Theorem",
        }
    }

    /// Kind without its payload, for comparisons.
    pub fn tag(self) -> DefKind {
        match self {
            DefKind::Variant(_) => DefKind::Variant(DefId(0)),
            other => other,
        }
    }
}

#[derive(Clone, Debug)]
pub struct DefInfo {
    pub name: String,
    pub kind: DefKind,
    pub span: Span,
    pub module: ModuleId,
}

#[derive(Clone, Debug)]
pub struct HirProgram {
    pub modules: Vec<HirModule>,
    pub defs: Vec<DefInfo>,
}

#[derive(Clone, Debug)]
pub struct HirModule {
    pub id: ModuleId,
    pub name: String,
    pub path: String,
    pub imports: Vec<HirImport>,
    pub items: Vec<HirItem>,
}

#[derive(Clone, Debug)]
pub struct HirImport {
    pub name: String,
    pub def: DefId,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Items
// ---------------------------------------------------------------------------

// Items are few and short-lived; boxing the large variant would only add noise.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug)]
pub enum HirItem {
    Fn(HirFn),
    Const(HirConst),
    Struct(HirStruct),
    Enum(HirEnum),
    TypeAlias(HirTypeAlias),
    Theorem(HirTheorem),
}

impl HirItem {
    pub fn span(&self) -> Span {
        match self {
            HirItem::Fn(item) => item.span,
            HirItem::Const(item) => item.span,
            HirItem::Struct(item) => item.span,
            HirItem::Enum(item) => item.span,
            HirItem::TypeAlias(item) => item.span,
            HirItem::Theorem(item) => item.span,
        }
    }
}

#[derive(Clone, Debug)]
pub struct HirFn {
    pub def: DefId,
    pub name: String,
    pub params: Vec<HirParam>,
    pub ret: Type,
    pub requires: Option<HirExpr>,
    pub ensures: Option<HirExpr>,
    pub body: HirBlock,
    /// All locals of the function, params first.
    pub locals: Vec<LocalInfo>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirParam {
    pub local: LocalId,
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct LocalInfo {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirConst {
    pub def: DefId,
    pub name: String,
    pub ty: Type,
    pub value: HirExpr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirStruct {
    pub def: DefId,
    pub name: String,
    pub fields: Vec<HirField>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirField {
    pub index: u32,
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirEnum {
    pub def: DefId,
    pub name: String,
    pub variants: Vec<HirVariant>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirVariant {
    pub def: DefId,
    pub name: String,
    pub fields: Vec<Type>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirTypeAlias {
    pub def: DefId,
    pub name: String,
    pub target: Type,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirTheorem {
    pub def: DefId,
    pub name: String,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Statements and expressions
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct HirBlock {
    pub stmts: Vec<HirStmt>,
    pub tail: Option<Box<HirExpr>>,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum HirStmt {
    Let(HirLet),
    Expr(HirExpr),
}

#[derive(Clone, Debug)]
pub struct HirLet {
    pub local: LocalId,
    pub name: String,
    pub mutable: bool,
    pub ty: Type,
    pub init: HirExpr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirExpr {
    pub kind: HirExprKind,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum HirExprKind {
    Int(i64),
    Bool(bool),
    Str(String),
    Local(LocalId),
    Item(DefId),
    Tuple(Vec<HirExpr>),
    Struct {
        def: DefId,
        fields: Vec<HirFieldInit>,
    },
    Field {
        base: Box<HirExpr>,
        index: u32,
        name: String,
    },
    Call {
        callee: Box<HirExpr>,
        args: Vec<HirExpr>,
    },
    Block(HirBlock),
    If {
        cond: Box<HirExpr>,
        then_block: HirBlock,
        else_branch: Option<Box<HirExpr>>,
    },
    While {
        cond: Box<HirExpr>,
        body: HirBlock,
    },
    Match {
        scrutinee: Box<HirExpr>,
        arms: Vec<HirMatchArm>,
    },
    Return(Option<Box<HirExpr>>),
    Break,
    Continue,
    Unary {
        op: crate::ast::UnaryOp,
        operand: Box<HirExpr>,
    },
    Binary {
        op: crate::ast::BinaryOp,
        lhs: Box<HirExpr>,
        rhs: Box<HirExpr>,
    },
    /// Recovery node produced after a semantic error.
    Error,
}

#[derive(Clone, Debug)]
pub struct HirFieldInit {
    pub index: u32,
    pub name: String,
    pub value: HirExpr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HirMatchArm {
    pub pattern: HirPattern,
    pub body: HirExpr,
    pub span: Span,
}

/// A resolved pattern. Bindings occupy [`LocalId`]s of the enclosing function.
#[derive(Clone, Debug)]
pub struct HirPattern {
    pub kind: HirPatternKind,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum HirPatternKind {
    Wildcard,
    Binding {
        local: LocalId,
        name: String,
    },
    Int(i64),
    Bool(bool),
    Variant {
        def: DefId,
        /// Variant index within the enum.
        index: u32,
        args: Vec<HirPattern>,
    },
    Tuple(Vec<HirPattern>),
    /// Recovery node produced after a semantic error.
    Error,
}

// ---------------------------------------------------------------------------
// Stable textual rendering (S-expressions)
// ---------------------------------------------------------------------------

impl HirProgram {
    /// Renders the HIR deterministically. `sources` is indexed by
    /// [`ModuleId`] and provides the text each module's spans refer to.
    pub fn sexpr(&self, sources: &[String]) -> String {
        let indexes: Vec<LineIndex> = sources.iter().map(|src| LineIndex::new(src)).collect();
        let mut printer = Printer {
            sources,
            indexes,
            module: ModuleId(0),
            out: String::new(),
        };
        printer.open(0, "program", None);
        for module in &self.modules {
            printer.module = module.id;
            printer.open(1, "module", None);
            printer.field_raw("id", module.id.0);
            printer.field_str("name", &module.name);
            printer.field_str("path", &module.path);
            for import in &module.imports {
                printer.open(2, "import", Some(import.span));
                printer.field_str("name", &import.name);
                printer.field_raw("def", import.def.0);
                printer.close();
            }
            for item in &module.items {
                write_item(&mut printer, item, 2);
            }
            printer.close();
        }
        printer.close();

        printer.out.push_str("\n== defs ==\n");
        for (id, def) in self.defs.iter().enumerate() {
            let span = printer.indexes[def.module.0 as usize]
                .render_span(printer.sources[def.module.0 as usize].as_str(), def.span);
            let parent = match def.kind {
                DefKind::Variant(parent) => format!(" parent={}", parent.0),
                _ => String::new(),
            };
            let _ = writeln!(
                printer.out,
                "{id} {} {}{parent} module={} @{span}",
                def.kind.name(),
                crate::ast::quote(&def.name),
                def.module.0,
            );
        }
        printer.out
    }
}

struct Printer<'a> {
    sources: &'a [String],
    indexes: Vec<LineIndex>,
    module: ModuleId,
    out: String,
}

impl Printer<'_> {
    fn open(&mut self, depth: usize, head: &str, span: Option<Span>) {
        if !self.out.is_empty() {
            self.out.push('\n');
        }
        for _ in 0..depth {
            self.out.push_str("  ");
        }
        self.out.push('(');
        self.out.push_str(head);
        if let Some(span) = span {
            self.span(span);
        }
    }

    fn span(&mut self, span: Span) {
        let index = &self.indexes[self.module.0 as usize];
        let src = self.sources[self.module.0 as usize].as_str();
        let (start_line, start_col) = index.line_col(src, span.start);
        let (end_line, end_col) = index.line_col(src, span.end);
        let _ = write!(self.out, " @{start_line}:{start_col}-{end_line}:{end_col}");
    }

    fn field_raw(&mut self, key: &str, value: impl std::fmt::Display) {
        self.out.push(' ');
        self.out.push_str(key);
        self.out.push('=');
        let _ = write!(self.out, "{value}");
    }

    fn field_str(&mut self, key: &str, value: &str) {
        self.out.push(' ');
        self.out.push_str(key);
        self.out.push('=');
        self.out.push_str(&crate::ast::quote(value));
    }

    fn field_type(&mut self, key: &str, ty: &Type) {
        self.out.push(' ');
        self.out.push_str(key);
        self.out.push('=');
        let _ = write!(self.out, "{ty}");
    }

    fn close(&mut self) {
        self.out.push(')');
    }
}

fn write_item(p: &mut Printer, item: &HirItem, depth: usize) {
    match item {
        HirItem::Fn(item) => write_fn(p, item, depth),
        HirItem::Const(item) => write_const(p, item, depth),
        HirItem::Struct(item) => write_struct(p, item, depth),
        HirItem::Enum(item) => write_enum(p, item, depth),
        HirItem::TypeAlias(item) => write_type_alias(p, item, depth),
        HirItem::Theorem(item) => write_theorem(p, item, depth),
    }
}

fn write_fn(p: &mut Printer, item: &HirFn, depth: usize) {
    p.open(depth, "fn", Some(item.span));
    p.field_raw("def", item.def.0);
    p.field_str("name", &item.name);
    p.field_type("ret", &item.ret);

    p.open(depth + 1, "params", None);
    for param in &item.params {
        p.open(depth + 2, "param", Some(param.span));
        p.field_raw("local", param.local.0);
        p.field_str("name", &param.name);
        p.field_type("type", &param.ty);
        p.close();
    }
    p.close();

    if let Some(requires) = &item.requires {
        p.open(depth + 1, "requires", None);
        write_expr(p, requires, depth + 2);
        p.close();
    }
    if let Some(ensures) = &item.ensures {
        p.open(depth + 1, "ensures", None);
        write_expr(p, ensures, depth + 2);
        p.close();
    }

    p.open(depth + 1, "locals", None);
    for (index, local) in item.locals.iter().enumerate() {
        if index < item.params.len() {
            continue; // params are listed above
        }
        p.open(depth + 2, "local", Some(local.span));
        p.field_raw("id", index);
        p.field_str("name", &local.name);
        p.field_raw("mutable", local.mutable);
        p.field_type("type", &local.ty);
        p.close();
    }
    p.close();

    write_block(p, &item.body, depth + 1);
    p.close();
}

fn write_const(p: &mut Printer, item: &HirConst, depth: usize) {
    p.open(depth, "const", Some(item.span));
    p.field_raw("def", item.def.0);
    p.field_str("name", &item.name);
    p.field_type("type", &item.ty);
    write_expr(p, &item.value, depth + 1);
    p.close();
}

fn write_struct(p: &mut Printer, item: &HirStruct, depth: usize) {
    p.open(depth, "struct", Some(item.span));
    p.field_raw("def", item.def.0);
    p.field_str("name", &item.name);
    for field in &item.fields {
        p.open(depth + 1, "field", Some(field.span));
        p.field_raw("index", field.index);
        p.field_str("name", &field.name);
        p.field_type("type", &field.ty);
        p.close();
    }
    p.close();
}

fn write_enum(p: &mut Printer, item: &HirEnum, depth: usize) {
    p.open(depth, "enum", Some(item.span));
    p.field_raw("def", item.def.0);
    p.field_str("name", &item.name);
    for variant in &item.variants {
        p.open(depth + 1, "variant", Some(variant.span));
        p.field_raw("def", variant.def.0);
        p.field_str("name", &variant.name);
        for field in &variant.fields {
            p.field_type("field", field);
        }
        p.close();
    }
    p.close();
}

fn write_type_alias(p: &mut Printer, item: &HirTypeAlias, depth: usize) {
    p.open(depth, "type-alias", Some(item.span));
    p.field_raw("def", item.def.0);
    p.field_str("name", &item.name);
    p.field_type("target", &item.target);
    p.close();
}

fn write_theorem(p: &mut Printer, item: &HirTheorem, depth: usize) {
    p.open(depth, "theorem", Some(item.span));
    p.field_raw("def", item.def.0);
    p.field_str("name", &item.name);
    p.close();
}

fn write_block(p: &mut Printer, block: &HirBlock, depth: usize) {
    p.open(depth, "block", Some(block.span));
    p.field_type("type", &block.ty);
    for stmt in &block.stmts {
        match stmt {
            HirStmt::Let(stmt) => {
                p.open(depth + 1, "let", Some(stmt.span));
                p.field_raw("local", stmt.local.0);
                p.field_str("name", &stmt.name);
                p.field_raw("mutable", stmt.mutable);
                p.field_type("type", &stmt.ty);
                write_expr(p, &stmt.init, depth + 2);
                p.close();
            }
            HirStmt::Expr(expr) => {
                p.open(depth + 1, "expr-stmt", None);
                write_expr(p, expr, depth + 2);
                p.close();
            }
        }
    }
    if let Some(tail) = &block.tail {
        p.open(depth + 1, "tail", None);
        write_expr(p, tail, depth + 2);
        p.close();
    }
    p.close();
}

fn write_expr(p: &mut Printer, expr: &HirExpr, depth: usize) {
    use HirExprKind::*;
    match &expr.kind {
        Int(value) => {
            p.open(depth, "int", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.field_raw("value", value);
            p.close();
        }
        Bool(value) => {
            p.open(depth, "bool", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.field_raw("value", value);
            p.close();
        }
        Str(value) => {
            p.open(depth, "str", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.field_str("value", value);
            p.close();
        }
        Local(id) => {
            p.open(depth, "local", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.field_raw("id", id.0);
            p.close();
        }
        Item(def) => {
            p.open(depth, "item", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.field_raw("def", def.0);
            p.close();
        }
        Tuple(elems) => {
            p.open(depth, "tuple", Some(expr.span));
            p.field_type("type", &expr.ty);
            for elem in elems {
                write_expr(p, elem, depth + 1);
            }
            p.close();
        }
        Struct { def, fields } => {
            p.open(depth, "struct-expr", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.field_raw("def", def.0);
            for field in fields {
                p.open(depth + 1, "field-init", Some(field.span));
                p.field_raw("index", field.index);
                p.field_str("name", &field.name);
                write_expr(p, &field.value, depth + 2);
                p.close();
            }
            p.close();
        }
        Field { base, index, name } => {
            p.open(depth, "field", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.field_raw("index", index);
            p.field_str("name", name);
            write_expr(p, base, depth + 1);
            p.close();
        }
        Call { callee, args } => {
            p.open(depth, "call", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.open(depth + 1, "callee", None);
            write_expr(p, callee, depth + 2);
            p.close();
            p.open(depth + 1, "args", None);
            for arg in args {
                write_expr(p, arg, depth + 2);
            }
            p.close();
            p.close();
        }
        Block(block) => write_block(p, block, depth),
        If {
            cond,
            then_block,
            else_branch,
        } => {
            p.open(depth, "if", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.open(depth + 1, "cond", None);
            write_expr(p, cond, depth + 2);
            p.close();
            p.open(depth + 1, "then", None);
            write_block(p, then_block, depth + 2);
            p.close();
            if let Some(else_branch) = else_branch {
                p.open(depth + 1, "else", None);
                write_expr(p, else_branch, depth + 2);
                p.close();
            }
            p.close();
        }
        While { cond, body } => {
            p.open(depth, "while", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.open(depth + 1, "cond", None);
            write_expr(p, cond, depth + 2);
            p.close();
            write_block(p, body, depth + 1);
            p.close();
        }
        Match { scrutinee, arms } => {
            p.open(depth, "match", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.open(depth + 1, "scrutinee", None);
            write_expr(p, scrutinee, depth + 2);
            p.close();
            for arm in arms {
                p.open(depth + 1, "arm", Some(arm.span));
                write_pattern(p, &arm.pattern, depth + 2);
                write_expr(p, &arm.body, depth + 2);
                p.close();
            }
            p.close();
        }
        Return(value) => {
            p.open(depth, "return", Some(expr.span));
            p.field_type("type", &expr.ty);
            if let Some(value) = value {
                write_expr(p, value, depth + 1);
            }
            p.close();
        }
        Break => {
            p.open(depth, "break", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.close();
        }
        Continue => {
            p.open(depth, "continue", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.close();
        }
        Unary { op, operand } => {
            p.open(depth, "unary", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.field_str("op", unary_op_str(*op));
            write_expr(p, operand, depth + 1);
            p.close();
        }
        Binary { op, lhs, rhs } => {
            p.open(depth, "binary", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.field_str("op", binary_op_str(*op));
            write_expr(p, lhs, depth + 1);
            write_expr(p, rhs, depth + 1);
            p.close();
        }
        Error => {
            p.open(depth, "error", Some(expr.span));
            p.field_type("type", &expr.ty);
            p.close();
        }
    }
}

fn unary_op_str(op: crate::ast::UnaryOp) -> &'static str {
    use crate::ast::UnaryOp::*;
    match op {
        Neg => "-",
        Not => "!",
        Ref => "&",
        RefMut => "&mut",
    }
}

fn binary_op_str(op: crate::ast::BinaryOp) -> &'static str {
    use crate::ast::BinaryOp::*;
    match op {
        Or => "||",
        And => "&&",
        Eq => "==",
        Ne => "!=",
        Lt => "<",
        Le => "<=",
        Gt => ">",
        Ge => ">=",
        Add => "+",
        Sub => "-",
        Mul => "*",
        Div => "/",
        Rem => "%",
    }
}

fn write_pattern(p: &mut Printer, pattern: &HirPattern, depth: usize) {
    match &pattern.kind {
        HirPatternKind::Wildcard => {
            p.open(depth, "pat-wildcard", Some(pattern.span));
            p.field_type("type", &pattern.ty);
            p.close();
        }
        HirPatternKind::Binding { local, name } => {
            p.open(depth, "pat-binding", Some(pattern.span));
            p.field_type("type", &pattern.ty);
            p.field_raw("local", local.0);
            p.field_str("name", name);
            p.close();
        }
        HirPatternKind::Int(value) => {
            p.open(depth, "pat-int", Some(pattern.span));
            p.field_type("type", &pattern.ty);
            p.field_raw("value", value);
            p.close();
        }
        HirPatternKind::Bool(value) => {
            p.open(depth, "pat-bool", Some(pattern.span));
            p.field_type("type", &pattern.ty);
            p.field_raw("value", value);
            p.close();
        }
        HirPatternKind::Variant { def, index, args } => {
            p.open(depth, "pat-variant", Some(pattern.span));
            p.field_type("type", &pattern.ty);
            p.field_raw("def", def.0);
            p.field_raw("variant", index);
            for arg in args {
                write_pattern(p, arg, depth + 1);
            }
            p.close();
        }
        HirPatternKind::Tuple(items) => {
            p.open(depth, "pat-tuple", Some(pattern.span));
            p.field_type("type", &pattern.ty);
            for item in items {
                write_pattern(p, item, depth + 1);
            }
            p.close();
        }
        HirPatternKind::Error => {
            p.open(depth, "pat-error", Some(pattern.span));
            p.field_type("type", &pattern.ty);
            p.close();
        }
    }
}
