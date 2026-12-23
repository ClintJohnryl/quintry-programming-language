//! The Quintry abstract syntax tree.
//!
//! The AST is produced by the parser and consumed by later phases. It is
//! independent of the parser implementation, owns its data, and preserves
//! source spans on every node.
//!
//! Grouping parentheses `(e)` do not produce a node; the inner expression is
//! returned unchanged.
//!
//! A stable textual rendering is provided by [`sexpr`] for golden tests and
//! the CLI. It is a deliberate format, not derived `Debug` output.

use std::fmt::Write as _;

use crate::diag::{LineIndex, Span};

// ---------------------------------------------------------------------------
// Shared nodes
// ---------------------------------------------------------------------------

/// An identifier occurrence. `name` is empty when the parser recovered from a
/// missing identifier.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

/// A `::`-separated path, e.g. `std::io::print`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Path {
    pub segments: Vec<Ident>,
    /// Turbofish arguments (`f::<Int>`). Only meaningful in expression paths;
    /// other uses are rejected during semantic analysis.
    pub generic_args: Vec<TypeExpr>,
    pub span: Span,
}

impl Path {
    pub fn as_string(&self) -> String {
        self.segments
            .iter()
            .map(|segment| segment.name.as_str())
            .collect::<Vec<_>>()
            .join("::")
    }
}

// ---------------------------------------------------------------------------
// Items
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Program {
    pub items: Vec<Item>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Item {
    Mod(ModDecl),
    Use(UseDecl),
    Fn(FnDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    TypeAlias(TypeAliasDecl),
    Const(ConstDecl),
    Theorem(TheoremDecl),
}

impl Item {
    pub fn span(&self) -> Span {
        match self {
            Item::Mod(decl) => decl.span,
            Item::Use(decl) => decl.span,
            Item::Fn(decl) => decl.span,
            Item::Struct(decl) => decl.span,
            Item::Enum(decl) => decl.span,
            Item::TypeAlias(decl) => decl.span,
            Item::Const(decl) => decl.span,
            Item::Theorem(decl) => decl.span,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ModDecl {
    pub name: Ident,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UseDecl {
    pub path: Path,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FnDecl {
    pub name: Ident,
    pub generics: Vec<Ident>,
    pub params: Vec<Param>,
    pub ret: Option<TypeExpr>,
    pub requires: Option<Expr>,
    pub ensures: Option<Expr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Param {
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StructDecl {
    pub name: Ident,
    pub generics: Vec<Ident>,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct EnumDecl {
    pub name: Ident,
    pub generics: Vec<Ident>,
    pub variants: Vec<VariantDecl>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VariantDecl {
    pub name: Ident,
    /// Payload types of a tuple variant, e.g. `Some(Int)`.
    pub fields: Vec<TypeExpr>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TypeAliasDecl {
    pub name: Ident,
    pub generics: Vec<Ident>,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ConstDecl {
    pub name: Ident,
    pub ty: TypeExpr,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TheoremDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub proposition: Expr,
    pub proof: ProofBlock,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ProofBlock {
    pub tactics: Vec<Tactic>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Tactic {
    pub name: Ident,
    pub arg: Option<Expr>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TypeExpr {
    pub kind: TypeExprKind,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TypeExprKind {
    Path {
        name: Ident,
        generics: Vec<TypeExpr>,
    },
    Tuple(Vec<TypeExpr>),
    Ref {
        mutable: bool,
        inner: Box<TypeExpr>,
    },
    Fn {
        params: Vec<TypeExpr>,
        ret: Option<Box<TypeExpr>>,
    },
    /// Recovery node produced after a syntax error.
    Error,
}

// ---------------------------------------------------------------------------
// Statements and blocks
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Block {
    pub statements: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Stmt {
    Let(LetStmt),
    Assign(AssignStmt),
    Expr(Expr),
}

/// `place = value;` - the target is validated as a place during semantic
/// analysis.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AssignStmt {
    pub target: Expr,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LetStmt {
    pub mutable: bool,
    pub name: Ident,
    pub ty: Option<TypeExpr>,
    pub init: Expr,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ExprKind {
    Int {
        value: i64,
    },
    Str {
        value: String,
    },
    Bool {
        value: bool,
    },
    Path(Path),
    Tuple(Vec<Expr>),
    Struct {
        path: Path,
        fields: Vec<FieldInit>,
    },
    Block(Block),
    If {
        cond: Box<Expr>,
        then_block: Block,
        else_branch: Option<Box<Expr>>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    While {
        cond: Box<Expr>,
        body: Block,
    },
    Return(Option<Box<Expr>>),
    Break,
    Continue,
    Unary {
        op: UnaryOp,
        operand: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    Field {
        base: Box<Expr>,
        field: Ident,
    },
    /// Recovery node produced after a syntax error.
    Error,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnaryOp {
    Neg,
    Not,
    Ref,
    RefMut,
    /// `*operand`
    Deref,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinaryOp {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

// ---------------------------------------------------------------------------
// Patterns
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PatternKind {
    Wildcard,
    Int {
        value: i64,
    },
    Bool {
        value: bool,
    },
    Path {
        path: Path,
        /// `Some` when written as a constructor with payload: `Some(x)`.
        args: Option<Vec<Pattern>>,
    },
    Tuple(Vec<Pattern>),
    /// Recovery node produced after a syntax error.
    Error,
}

// ---------------------------------------------------------------------------
// Stable textual rendering (S-expressions)
// ---------------------------------------------------------------------------

/// Renders a program as a deterministic indented S-expression with
/// `line:col-line:col` spans. Used by golden tests and the CLI.
pub fn sexpr(program: &Program, src: &str) -> String {
    let mut printer = Printer {
        src,
        index: LineIndex::new(src),
        out: String::new(),
    };
    write_program(program, &mut printer, 0);
    printer.out
}

struct Printer<'src> {
    src: &'src str,
    index: LineIndex,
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
        let (start_line, start_col) = self.index.line_col(self.src, span.start);
        let (end_line, end_col) = self.index.line_col(self.src, span.end);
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
        self.out.push_str(&quote(value));
    }

    fn raw(&mut self, text: &str) {
        self.out.push_str(text);
    }

    fn close(&mut self) {
        self.out.push(')');
    }
}

/// Quotes a string for the S-expression format with explicit escapes.
pub(crate) fn quote(value: &str) -> String {
    let mut out = String::from("\"");
    for c in value.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\0' => out.push_str("\\0"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn write_program(program: &Program, p: &mut Printer, depth: usize) {
    p.open(depth, "program", None);
    for item in &program.items {
        write_item(item, p, depth + 1);
    }
    p.close();
}

fn write_item(item: &Item, p: &mut Printer, depth: usize) {
    match item {
        Item::Mod(decl) => write_mod(decl, p, depth),
        Item::Use(decl) => write_use(decl, p, depth),
        Item::Fn(decl) => write_fn(decl, p, depth),
        Item::Struct(decl) => write_struct(decl, p, depth),
        Item::Enum(decl) => write_enum(decl, p, depth),
        Item::TypeAlias(decl) => write_type_alias(decl, p, depth),
        Item::Const(decl) => write_const(decl, p, depth),
        Item::Theorem(decl) => write_theorem(decl, p, depth),
    }
}

fn write_generics(generics: &[Ident], p: &mut Printer, depth: usize) {
    p.open(depth, "generics", None);
    for generic in generics {
        p.raw(" ");
        p.raw(&generic.name);
    }
    p.close();
}

fn write_mod(decl: &ModDecl, p: &mut Printer, depth: usize) {
    p.open(depth, "mod", Some(decl.span));
    p.field_str("name", &decl.name.name);
    p.close();
}

fn write_use(decl: &UseDecl, p: &mut Printer, depth: usize) {
    p.open(depth, "use", Some(decl.span));
    write_path(&decl.path, p, depth + 1);
    p.close();
}

fn write_fn(decl: &FnDecl, p: &mut Printer, depth: usize) {
    p.open(depth, "fn", Some(decl.span));
    p.field_str("name", &decl.name.name);
    write_generics(&decl.generics, p, depth + 1);

    p.open(depth + 1, "params", None);
    for param in &decl.params {
        write_param(param, p, depth + 2);
    }
    p.close();

    if let Some(ret) = &decl.ret {
        p.open(depth + 1, "ret", None);
        write_type(ret, p, depth + 2);
        p.close();
    }
    if let Some(requires) = &decl.requires {
        p.open(depth + 1, "requires", None);
        write_expr(requires, p, depth + 2);
        p.close();
    }
    if let Some(ensures) = &decl.ensures {
        p.open(depth + 1, "ensures", None);
        write_expr(ensures, p, depth + 2);
        p.close();
    }

    write_block(&decl.body, p, depth + 1);
    p.close();
}

fn write_param(param: &Param, p: &mut Printer, depth: usize) {
    p.open(depth, "param", Some(param.span));
    p.field_str("name", &param.name.name);
    write_type(&param.ty, p, depth + 1);
    p.close();
}

fn write_struct(decl: &StructDecl, p: &mut Printer, depth: usize) {
    p.open(depth, "struct", Some(decl.span));
    p.field_str("name", &decl.name.name);
    write_generics(&decl.generics, p, depth + 1);

    p.open(depth + 1, "fields", None);
    for field in &decl.fields {
        p.open(depth + 2, "field", Some(field.span));
        p.field_str("name", &field.name.name);
        write_type(&field.ty, p, depth + 3);
        p.close();
    }
    p.close();
    p.close();
}

fn write_enum(decl: &EnumDecl, p: &mut Printer, depth: usize) {
    p.open(depth, "enum", Some(decl.span));
    p.field_str("name", &decl.name.name);
    write_generics(&decl.generics, p, depth + 1);

    p.open(depth + 1, "variants", None);
    for variant in &decl.variants {
        p.open(depth + 2, "variant", Some(variant.span));
        p.field_str("name", &variant.name.name);
        if !variant.fields.is_empty() {
            p.open(depth + 3, "field-types", None);
            for field in &variant.fields {
                write_type(field, p, depth + 4);
            }
            p.close();
        }
        p.close();
    }
    p.close();
    p.close();
}

fn write_type_alias(decl: &TypeAliasDecl, p: &mut Printer, depth: usize) {
    p.open(depth, "type-alias", Some(decl.span));
    p.field_str("name", &decl.name.name);
    write_generics(&decl.generics, p, depth + 1);
    write_type(&decl.ty, p, depth + 1);
    p.close();
}

fn write_const(decl: &ConstDecl, p: &mut Printer, depth: usize) {
    p.open(depth, "const", Some(decl.span));
    p.field_str("name", &decl.name.name);
    write_type(&decl.ty, p, depth + 1);
    write_expr(&decl.value, p, depth + 1);
    p.close();
}

fn write_theorem(decl: &TheoremDecl, p: &mut Printer, depth: usize) {
    p.open(depth, "theorem", Some(decl.span));
    p.field_str("name", &decl.name.name);
    p.open(depth + 1, "params", None);
    for param in &decl.params {
        write_param(param, p, depth + 2);
    }
    p.close();
    p.open(depth + 1, "proposition", None);
    write_expr(&decl.proposition, p, depth + 2);
    p.close();
    write_proof(&decl.proof, p, depth + 1);
    p.close();
}

fn write_proof(proof: &ProofBlock, p: &mut Printer, depth: usize) {
    p.open(depth, "proof", Some(proof.span));
    for tactic in &proof.tactics {
        p.open(depth + 1, "tactic", Some(tactic.span));
        p.field_str("name", &tactic.name.name);
        if let Some(arg) = &tactic.arg {
            write_expr(arg, p, depth + 2);
        }
        p.close();
    }
    p.close();
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

fn write_type(ty: &TypeExpr, p: &mut Printer, depth: usize) {
    match &ty.kind {
        TypeExprKind::Path { name, generics } => {
            p.open(depth, "type-path", Some(ty.span));
            p.field_str("name", &name.name);
            if !generics.is_empty() {
                p.open(depth + 1, "type-args", None);
                for generic in generics {
                    write_type(generic, p, depth + 2);
                }
                p.close();
            }
            p.close();
        }
        TypeExprKind::Tuple(elems) => {
            p.open(depth, "type-tuple", Some(ty.span));
            for elem in elems {
                write_type(elem, p, depth + 1);
            }
            p.close();
        }
        TypeExprKind::Ref { mutable, inner } => {
            p.open(depth, "type-ref", Some(ty.span));
            p.field_raw("mutable", mutable);
            write_type(inner, p, depth + 1);
            p.close();
        }
        TypeExprKind::Fn { params, ret } => {
            p.open(depth, "type-fn", Some(ty.span));
            p.open(depth + 1, "params", None);
            for param in params {
                write_type(param, p, depth + 2);
            }
            p.close();
            if let Some(ret) = ret {
                p.open(depth + 1, "ret", None);
                write_type(ret, p, depth + 2);
                p.close();
            }
            p.close();
        }
        TypeExprKind::Error => {
            p.open(depth, "type-error", Some(ty.span));
            p.close();
        }
    }
}

// ---------------------------------------------------------------------------
// Blocks and statements
// ---------------------------------------------------------------------------

fn write_block(block: &Block, p: &mut Printer, depth: usize) {
    p.open(depth, "block", Some(block.span));
    for stmt in &block.statements {
        match stmt {
            Stmt::Let(stmt) => {
                p.open(depth + 1, "let", Some(stmt.span));
                p.field_raw("mutable", stmt.mutable);
                p.field_str("name", &stmt.name.name);
                if let Some(ty) = &stmt.ty {
                    p.open(depth + 2, "type-annotation", None);
                    write_type(ty, p, depth + 3);
                    p.close();
                }
                write_expr(&stmt.init, p, depth + 2);
                p.close();
            }
            Stmt::Assign(stmt) => {
                p.open(depth + 1, "assign", Some(stmt.span));
                p.open(depth + 2, "target", None);
                write_expr(&stmt.target, p, depth + 3);
                p.close();
                p.open(depth + 2, "value", None);
                write_expr(&stmt.value, p, depth + 3);
                p.close();
                p.close();
            }
            Stmt::Expr(expr) => {
                p.open(depth + 1, "expr-stmt", None);
                write_expr(expr, p, depth + 2);
                p.close();
            }
        }
    }
    if let Some(tail) = &block.tail {
        p.open(depth + 1, "tail", None);
        write_expr(tail, p, depth + 2);
        p.close();
    }
    p.close();
}

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

fn write_path(path: &Path, p: &mut Printer, depth: usize) {
    p.open(depth, "path", Some(path.span));
    p.field_str("name", &path.as_string());
    p.close();
}

fn unary_op_str(op: UnaryOp) -> &'static str {
    match op {
        UnaryOp::Neg => "-",
        UnaryOp::Not => "!",
        UnaryOp::Ref => "&",
        UnaryOp::RefMut => "&mut",
        UnaryOp::Deref => "*",
    }
}

fn binary_op_str(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Or => "||",
        BinaryOp::And => "&&",
        BinaryOp::Eq => "==",
        BinaryOp::Ne => "!=",
        BinaryOp::Lt => "<",
        BinaryOp::Le => "<=",
        BinaryOp::Gt => ">",
        BinaryOp::Ge => ">=",
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Div => "/",
        BinaryOp::Rem => "%",
    }
}

fn write_expr(expr: &Expr, p: &mut Printer, depth: usize) {
    match &expr.kind {
        ExprKind::Int { value } => {
            p.open(depth, "int", Some(expr.span));
            p.field_raw("value", value);
            p.close();
        }
        ExprKind::Str { value } => {
            p.open(depth, "str", Some(expr.span));
            p.field_str("value", value);
            p.close();
        }
        ExprKind::Bool { value } => {
            p.open(depth, "bool", Some(expr.span));
            p.field_raw("value", value);
            p.close();
        }
        ExprKind::Path(path) => write_path(path, p, depth),
        ExprKind::Tuple(elems) => {
            p.open(depth, "tuple", Some(expr.span));
            for elem in elems {
                write_expr(elem, p, depth + 1);
            }
            p.close();
        }
        ExprKind::Struct { path, fields } => {
            p.open(depth, "struct-expr", Some(expr.span));
            write_path(path, p, depth + 1);
            for field in fields {
                p.open(depth + 1, "field-init", Some(field.span));
                p.field_str("name", &field.name.name);
                write_expr(&field.value, p, depth + 2);
                p.close();
            }
            p.close();
        }
        ExprKind::Block(block) => write_block(block, p, depth),
        ExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            p.open(depth, "if", Some(expr.span));
            p.open(depth + 1, "condition", None);
            write_expr(cond, p, depth + 2);
            p.close();
            p.open(depth + 1, "then", None);
            write_block(then_block, p, depth + 2);
            p.close();
            if let Some(else_branch) = else_branch {
                p.open(depth + 1, "else", None);
                write_expr(else_branch, p, depth + 2);
                p.close();
            }
            p.close();
        }
        ExprKind::Match { scrutinee, arms } => {
            p.open(depth, "match", Some(expr.span));
            p.open(depth + 1, "scrutinee", None);
            write_expr(scrutinee, p, depth + 2);
            p.close();
            p.open(depth + 1, "arms", None);
            for arm in arms {
                p.open(depth + 2, "arm", Some(arm.span));
                write_pattern(&arm.pattern, p, depth + 3);
                write_expr(&arm.body, p, depth + 3);
                p.close();
            }
            p.close();
            p.close();
        }
        ExprKind::While { cond, body } => {
            p.open(depth, "while", Some(expr.span));
            p.open(depth + 1, "condition", None);
            write_expr(cond, p, depth + 2);
            p.close();
            write_block(body, p, depth + 1);
            p.close();
        }
        ExprKind::Return(value) => {
            p.open(depth, "return", Some(expr.span));
            if let Some(value) = value {
                write_expr(value, p, depth + 1);
            }
            p.close();
        }
        ExprKind::Break => {
            p.open(depth, "break", Some(expr.span));
            p.close();
        }
        ExprKind::Continue => {
            p.open(depth, "continue", Some(expr.span));
            p.close();
        }
        ExprKind::Unary { op, operand } => {
            p.open(depth, "unary", Some(expr.span));
            p.field_str("op", unary_op_str(*op));
            write_expr(operand, p, depth + 1);
            p.close();
        }
        ExprKind::Binary { op, lhs, rhs } => {
            p.open(depth, "binary", Some(expr.span));
            p.field_str("op", binary_op_str(*op));
            write_expr(lhs, p, depth + 1);
            write_expr(rhs, p, depth + 1);
            p.close();
        }
        ExprKind::Call { callee, args } => {
            p.open(depth, "call", Some(expr.span));
            p.open(depth + 1, "callee", None);
            write_expr(callee, p, depth + 2);
            p.close();
            p.open(depth + 1, "args", None);
            for arg in args {
                write_expr(arg, p, depth + 2);
            }
            p.close();
            p.close();
        }
        ExprKind::Field { base, field } => {
            p.open(depth, "field", Some(expr.span));
            p.field_str("name", &field.name);
            write_expr(base, p, depth + 1);
            p.close();
        }
        ExprKind::Error => {
            p.open(depth, "error", Some(expr.span));
            p.close();
        }
    }
}

// ---------------------------------------------------------------------------
// Patterns
// ---------------------------------------------------------------------------

fn write_pattern(pattern: &Pattern, p: &mut Printer, depth: usize) {
    match &pattern.kind {
        PatternKind::Wildcard => {
            p.open(depth, "wildcard", Some(pattern.span));
            p.close();
        }
        PatternKind::Int { value } => {
            p.open(depth, "pat-int", Some(pattern.span));
            p.field_raw("value", value);
            p.close();
        }
        PatternKind::Bool { value } => {
            p.open(depth, "pat-bool", Some(pattern.span));
            p.field_raw("value", value);
            p.close();
        }
        PatternKind::Path { path, args } => {
            p.open(depth, "pat-path", Some(pattern.span));
            write_path(path, p, depth + 1);
            if let Some(args) = args {
                p.open(depth + 1, "args", None);
                for arg in args {
                    write_pattern(arg, p, depth + 2);
                }
                p.close();
            }
            p.close();
        }
        PatternKind::Tuple(items) => {
            p.open(depth, "pat-tuple", Some(pattern.span));
            for item in items {
                write_pattern(item, p, depth + 1);
            }
            p.close();
        }
        PatternKind::Error => {
            p.open(depth, "pat-error", Some(pattern.span));
            p.close();
        }
    }
}
