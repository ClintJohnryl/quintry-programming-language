//! Recursive-descent parser with Pratt expression parsing.
//!
//! The parser never panics on malformed input: it produces a best-effort AST,
//! structured diagnostics, and recovers by synchronizing on statement,
//! declaration, and item boundaries. Every loop either consumes input or
//! terminates.
//!
//! Diagnostic codes:
//! - `E0201` integer literal out of range
//! - `E0202` expected token
//! - `E0203` expected expression
//! - `E0204` expected item
//! - `E0205` expected type
//! - `E0206` expected pattern

use crate::ast::*;
// `Ident` names both an AST type and a token variant; the explicit import
// picks the AST type (token uses are written `TokenKind::Ident`).
use crate::ast::Ident;
use crate::diag::{Diag, Span};
use crate::lexer::{Token, TokenKind};
use TokenKind::*;

pub struct ParseOutput {
    pub program: Program,
    pub diagnostics: Vec<Diag>,
}

/// Parses a token stream produced by [`crate::lexer::lex`].
///
/// Invalid tokens are skipped: the lexer has already reported them and they
/// carry no syntax.
pub fn parse(src: &str, tokens: &[Token]) -> ParseOutput {
    let tokens: Vec<Token> = tokens
        .iter()
        .copied()
        .filter(|token| token.kind != Error)
        .collect();
    let mut parser = Parser {
        src,
        tokens,
        pos: 0,
        diagnostics: Vec::new(),
        restrict_struct: false,
        gensym: 0,
    };
    let program = parser.parse_program();
    ParseOutput {
        program,
        diagnostics: parser.diagnostics,
    }
}

struct Parser<'src> {
    src: &'src str,
    tokens: Vec<Token>,
    pos: usize,
    diagnostics: Vec<Diag>,
    /// When set, a path followed by `{` is not treated as a struct literal.
    /// Used in `if`/`while`/`match` conditions and before `{`-delimited
    /// continuations (contracts, theorem propositions).
    restrict_struct: bool,
    /// Counter for hygienic names introduced by desugaring. Generated names
    /// contain `#`, which the lexer can never produce, so they cannot collide
    /// with a user binding.
    gensym: u32,
}

impl<'src> Parser<'src> {
    // -- primitives ---------------------------------------------------------

    fn peek(&self) -> TokenKind {
        self.tokens.get(self.pos).map_or(Eof, |token| token.kind)
    }

    fn at(&self, kind: TokenKind) -> bool {
        self.peek() == kind
    }

    fn peek_span(&self) -> Span {
        self.tokens
            .get(self.pos)
            .map_or_else(|| self.prev_span(), |token| token.span)
    }

    fn prev_span(&self) -> Span {
        if self.pos == 0 {
            self.tokens
                .first()
                .map_or(Span::default(), |token| token.span)
        } else {
            self.tokens[self.pos - 1].span
        }
    }

    fn bump(&mut self) -> Token {
        let token = self.tokens.get(self.pos).copied().unwrap_or(Token {
            kind: Eof,
            span: self.prev_span(),
        });
        if self.pos < self.tokens.len() {
            self.pos += 1;
        }
        token
    }

    fn eat(&mut self, kind: TokenKind) -> Option<Token> {
        if self.at(kind) {
            Some(self.bump())
        } else {
            None
        }
    }

    /// Consumes `kind` if present, otherwise reports an error.
    fn expect(&mut self, kind: TokenKind) -> bool {
        if self.at(kind) {
            self.bump();
            true
        } else {
            self.error_expected(describe(kind));
            false
        }
    }

    fn text(&self, token: Token) -> &'src str {
        let src: &'src str = self.src;
        &src[token.span.range()]
    }

    // -- diagnostics --------------------------------------------------------

    fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics.push(Diag::error(code, span, message));
    }

    fn error_expected(&mut self, what: &str) {
        let span = self.peek_span();
        let found = describe(self.peek());
        self.error("E0202", span, format!("expected {what}, found {found}"));
    }

    /// Consumes tokens until one of `stops` is at the front, or EOF.
    fn skip_until(&mut self, stops: &[TokenKind]) {
        while !self.at(Eof) && !stops.contains(&self.peek()) {
            self.bump();
        }
    }

    fn expect_ident(&mut self) -> Ident {
        if self.at(TokenKind::Ident) {
            let token = self.bump();
            Ident {
                name: self.text(token).to_string(),
                span: token.span,
            }
        } else {
            self.error_expected("an identifier");
            Ident {
                name: String::new(),
                span: self.peek_span(),
            }
        }
    }

    fn expect_semi(&mut self) -> Span {
        self.expect(Semi);
        self.prev_span()
    }

    // -- program and items ---------------------------------------------------

    fn parse_program(&mut self) -> Program {
        let mut items = Vec::new();
        while !self.at(Eof) {
            let before = self.pos;
            if is_item_start(self.peek()) {
                items.push(self.parse_item());
            } else {
                let span = self.peek_span();
                let found = describe(self.peek());
                self.error("E0204", span, format!("expected an item, found {found}"));
                // Skip the rest of the malformed item, resuming at the next
                // item start (or EOF) to avoid one error per stray token.
                while !self.at(Eof) && !is_item_start(self.peek()) {
                    self.bump();
                }
            }
            if self.pos == before {
                self.bump();
            }
        }
        Program { items }
    }

    fn parse_item(&mut self) -> Item {
        match self.peek() {
            Mod => Item::Mod(self.parse_mod()),
            Use => Item::Use(self.parse_use()),
            Fn => Item::Fn(self.parse_fn()),
            Struct => Item::Struct(self.parse_struct()),
            Enum => Item::Enum(self.parse_enum()),
            Type => Item::TypeAlias(self.parse_type_alias()),
            Const => Item::Const(self.parse_const()),
            Theorem => Item::Theorem(self.parse_theorem()),
            _ => unreachable!("caller checked item start"),
        }
    }

    fn parse_mod(&mut self) -> ModDecl {
        let start = self.bump().span;
        let name = self.expect_ident();
        let end = self.expect_semi();
        ModDecl {
            name,
            span: start.join(end),
        }
    }

    fn parse_use(&mut self) -> UseDecl {
        let start = self.bump().span;
        let path = self.parse_path();
        let end = self.expect_semi();
        UseDecl {
            path,
            span: start.join(end),
        }
    }

    fn parse_path(&mut self) -> Path {
        let first = self.expect_ident();
        let mut span = first.span;
        let mut segments = vec![first];
        let mut generic_args = Vec::new();
        while self.at(ColonColon) {
            self.bump();
            if self.at(Lt) {
                // Turbofish: `f::<Int>` (the `::` has been consumed).
                generic_args = self.parse_type_args();
                span = span.join(self.prev_span());
                break;
            }
            let segment = self.expect_ident();
            span = span.join(segment.span);
            segments.push(segment);
        }
        Path {
            segments,
            generic_args,
            span,
        }
    }

    fn parse_fn(&mut self) -> FnDecl {
        let start = self.bump().span;
        let name = self.expect_ident();
        let generics = if self.at(Lt) {
            self.parse_generics()
        } else {
            Vec::new()
        };
        let params = self.parse_params();
        let ret = if self.eat(Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        // Any number of `requires`/`ensures` clauses, in any order.
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        loop {
            if self.eat(Requires).is_some() {
                requires.push(self.parse_expr_no_struct());
            } else if self.eat(Ensures).is_some() {
                ensures.push(self.parse_expr_no_struct());
            } else {
                break;
            }
        }
        let body = self.parse_block();
        let span = start.join(body.span);
        FnDecl {
            name,
            generics,
            params,
            ret,
            requires,
            ensures,
            body,
            span,
        }
    }

    fn parse_generics(&mut self) -> Vec<Ident> {
        self.bump(); // `<`
        let mut generics = Vec::new();
        loop {
            if self.at(Gt) {
                self.bump();
                break;
            }
            if self.at(Eof) {
                self.error_expected("`>`");
                break;
            }
            let before = self.pos;
            generics.push(self.expect_ident());
            if self.eat(Comma).is_none() && !self.at(Gt) {
                self.error_expected("`,` or `>`");
                self.skip_until(&[Comma, Gt]);
                self.eat(Comma);
            }
            if self.pos == before {
                self.bump();
            }
        }
        generics
    }

    fn parse_params(&mut self) -> Vec<Param> {
        self.expect(LParen);
        let mut params = Vec::new();
        loop {
            if self.at(RParen) {
                self.bump();
                break;
            }
            if self.at(Eof) || self.at(LBrace) {
                self.error_expected("`)`");
                break;
            }
            let before = self.pos;
            let name = self.expect_ident();
            self.expect(Colon);
            let ty = self.parse_type();
            if self.pos == before {
                self.bump();
                continue;
            }
            params.push(Param {
                span: name.span.join(ty.span),
                name,
                ty,
            });
            if self.eat(Comma).is_none() && !self.at(RParen) && !self.at(LBrace) {
                self.error_expected("`,` or `)`");
                self.skip_until(&[Comma, RParen, LBrace]);
                self.eat(Comma);
            }
        }
        params
    }

    fn parse_struct(&mut self) -> StructDecl {
        let start = self.bump().span;
        let name = self.expect_ident();
        let generics = if self.at(Lt) {
            self.parse_generics()
        } else {
            Vec::new()
        };
        let mut fields = Vec::new();
        if self.expect(LBrace) {
            loop {
                if self.at(RBrace) {
                    self.bump();
                    break;
                }
                if self.at(Eof) {
                    self.error_expected("`}`");
                    break;
                }
                let before = self.pos;
                let field_name = self.expect_ident();
                self.expect(Colon);
                let ty = self.parse_type();
                fields.push(FieldDecl {
                    span: field_name.span.join(ty.span),
                    name: field_name,
                    ty,
                });
                if self.eat(Comma).is_none() && !self.at(RBrace) {
                    self.error_expected("`,` or `}`");
                }
                if self.pos == before {
                    self.bump();
                }
            }
        }
        let span = start.join(self.prev_span());
        StructDecl {
            name,
            generics,
            fields,
            span,
        }
    }

    fn parse_enum(&mut self) -> EnumDecl {
        let start = self.bump().span;
        let name = self.expect_ident();
        let generics = if self.at(Lt) {
            self.parse_generics()
        } else {
            Vec::new()
        };
        let mut variants = Vec::new();
        if self.expect(LBrace) {
            loop {
                if self.at(RBrace) {
                    self.bump();
                    break;
                }
                if self.at(Eof) {
                    self.error_expected("`}`");
                    break;
                }
                let before = self.pos;
                let variant_name = self.expect_ident();
                let mut fields = Vec::new();
                if self.eat(LParen).is_some() {
                    loop {
                        if self.at(RParen) {
                            self.bump();
                            break;
                        }
                        if self.at(Eof) {
                            self.error_expected("`)`");
                            break;
                        }
                        let field_before = self.pos;
                        fields.push(self.parse_type());
                        if self.eat(Comma).is_none() && !self.at(RParen) {
                            self.error_expected("`,` or `)`");
                        }
                        if self.pos == field_before {
                            self.bump();
                        }
                    }
                }
                variants.push(VariantDecl {
                    span: variant_name.span.join(self.prev_span()),
                    name: variant_name,
                    fields,
                });
                if self.eat(Comma).is_none() && !self.at(RBrace) {
                    self.error_expected("`,` or `}`");
                }
                if self.pos == before {
                    self.bump();
                }
            }
        }
        let span = start.join(self.prev_span());
        EnumDecl {
            name,
            generics,
            variants,
            span,
        }
    }

    fn parse_type_alias(&mut self) -> TypeAliasDecl {
        let start = self.bump().span;
        let name = self.expect_ident();
        let generics = if self.at(Lt) {
            self.parse_generics()
        } else {
            Vec::new()
        };
        self.expect(Eq);
        let ty = self.parse_type();
        let end = self.expect_semi();
        TypeAliasDecl {
            name,
            generics,
            ty,
            span: start.join(end),
        }
    }

    fn parse_const(&mut self) -> ConstDecl {
        let start = self.bump().span;
        let name = self.expect_ident();
        self.expect(Colon);
        let ty = self.parse_type();
        self.expect(Eq);
        let value = self.parse_expr();
        let end = self.expect_semi();
        ConstDecl {
            name,
            ty,
            value,
            span: start.join(end),
        }
    }

    fn parse_theorem(&mut self) -> TheoremDecl {
        let start = self.bump().span;
        let name = self.expect_ident();
        let params = self.parse_params();
        self.expect(Colon);
        let proposition = self.parse_prop();
        let proof = self.parse_proof_block();
        let span = start.join(proof.span);
        TheoremDecl {
            name,
            params,
            proposition,
            proof,
            span,
        }
    }

    fn parse_proof_block(&mut self) -> ProofBlock {
        let start = self.peek_span();
        let mut statements = Vec::new();
        if !self.expect(LBrace) {
            return ProofBlock {
                statements,
                span: start,
            };
        }
        loop {
            if self.at(RBrace) {
                self.bump();
                break;
            }
            if self.at(Eof) {
                self.error_expected("`}`");
                break;
            }
            let before = self.pos;
            if let Some(statement) = self.parse_proof_stmt() {
                statements.push(statement);
            }
            if self.pos == before {
                self.bump();
            }
        }
        ProofBlock {
            statements,
            span: start.join(self.prev_span()),
        }
    }

    fn parse_proof_stmt(&mut self) -> Option<ProofStmt> {
        let start = self.peek_span();
        if !self.at(TokenKind::Ident) {
            self.error_expected("a proof step");
            return None;
        }
        let keyword = self.bump();
        let keyword_text = self.text(keyword).to_string();
        let statement = match keyword_text.as_str() {
            "assume" => {
                let name = self.expect_ident();
                self.expect(Colon);
                let proposition = self.parse_prop();
                self.expect(Semi);
                ProofStmt::Assume {
                    name,
                    proposition,
                    span: start.join(self.prev_span()),
                }
            }
            "exact" => {
                let name = self.expect_ident();
                self.expect(Semi);
                ProofStmt::Exact {
                    name,
                    span: start.join(self.prev_span()),
                }
            }
            "intro" => {
                let name = self.expect_ident();
                self.expect(Colon);
                let proposition = self.parse_prop();
                let body = self.parse_proof_block();
                ProofStmt::Intro {
                    name,
                    proposition,
                    body,
                    span: start.join(self.prev_span()),
                }
            }
            "apply" => {
                let function = self.expect_ident();
                self.expect(LParen);
                let argument = self.expect_ident();
                self.expect(RParen);
                self.expect(Semi);
                ProofStmt::Apply {
                    function,
                    argument,
                    span: start.join(self.prev_span()),
                }
            }
            "split" => {
                let left = self.parse_proof_block();
                let right = self.parse_proof_block();
                ProofStmt::Split {
                    left,
                    right,
                    span: start.join(self.prev_span()),
                }
            }
            "first" | "second" => {
                self.expect(LParen);
                let name = self.expect_ident();
                self.expect(RParen);
                self.expect(Semi);
                let span = start.join(self.prev_span());
                if keyword_text == "first" {
                    ProofStmt::First { name, span }
                } else {
                    ProofStmt::Second { name, span }
                }
            }
            "left" | "right" => {
                let body = self.parse_proof_block();
                let span = start.join(self.prev_span());
                if keyword_text == "left" {
                    ProofStmt::Left { body, span }
                } else {
                    ProofStmt::Right { body, span }
                }
            }
            "cases" => {
                let scrutinee = self.expect_ident();
                self.expect(LBrace);
                let left_name = self.expect_ident();
                self.expect(Colon);
                let left_proposition = self.parse_prop();
                self.expect(FatArrow);
                let left_body = self.parse_proof_block();
                self.expect(Comma);
                let right_name = self.expect_ident();
                self.expect(Colon);
                let right_proposition = self.parse_prop();
                self.expect(FatArrow);
                let right_body = self.parse_proof_block();
                self.expect(RBrace);
                ProofStmt::Cases {
                    scrutinee,
                    left_name,
                    left_proposition,
                    left_body,
                    right_name,
                    right_proposition,
                    right_body,
                    span: start.join(self.prev_span()),
                }
            }
            "trivial" => {
                self.expect(Semi);
                ProofStmt::Trivial {
                    span: start.join(self.prev_span()),
                }
            }
            "absurd" => {
                self.expect(LParen);
                let name = self.expect_ident();
                self.expect(RParen);
                self.expect(Semi);
                ProofStmt::Absurd {
                    name,
                    span: start.join(self.prev_span()),
                }
            }
            other => {
                self.error("E0203", start, format!("unknown proof step `{other}`"));
                return None;
            }
        };
        Some(statement)
    }

    // -- QPT propositions -------------------------------------------------------

    fn parse_prop(&mut self) -> PropExpr {
        self.parse_prop_imp()
    }

    fn parse_prop_imp(&mut self) -> PropExpr {
        let left = self.parse_prop_or();
        if self.eat(Arrow).is_some() {
            let right = self.parse_prop_imp();
            let span = left.span.join(right.span);
            return PropExpr {
                kind: PropExprKind::Imp(Box::new(left), Box::new(right)),
                span,
            };
        }
        left
    }

    fn parse_prop_or(&mut self) -> PropExpr {
        let mut left = self.parse_prop_and();
        while self.eat(OrOr).is_some() {
            let right = self.parse_prop_and();
            let span = left.span.join(right.span);
            left = PropExpr {
                kind: PropExprKind::Or(Box::new(left), Box::new(right)),
                span,
            };
        }
        left
    }

    fn parse_prop_and(&mut self) -> PropExpr {
        let mut left = self.parse_prop_atom();
        while self.eat(AndAnd).is_some() {
            let right = self.parse_prop_atom();
            let span = left.span.join(right.span);
            left = PropExpr {
                kind: PropExprKind::And(Box::new(left), Box::new(right)),
                span,
            };
        }
        left
    }

    fn parse_prop_atom(&mut self) -> PropExpr {
        let span = self.peek_span();
        match self.peek() {
            True => {
                self.bump();
                PropExpr {
                    kind: PropExprKind::True,
                    span,
                }
            }
            False => {
                self.bump();
                PropExpr {
                    kind: PropExprKind::False,
                    span,
                }
            }
            TokenKind::Ident => {
                let ident = self.expect_ident();
                PropExpr {
                    kind: PropExprKind::Atom(ident),
                    span,
                }
            }
            LParen => {
                self.bump();
                let inner = self.parse_prop();
                self.expect(RParen);
                PropExpr {
                    kind: inner.kind,
                    span: span.join(self.prev_span()),
                }
            }
            _ => {
                self.error_expected("a proposition");
                PropExpr {
                    kind: PropExprKind::True,
                    span,
                }
            }
        }
    }

    // -- types ---------------------------------------------------------------

    fn parse_type(&mut self) -> TypeExpr {
        let start = self.peek_span();
        match self.peek() {
            Ident => {
                let name = self.expect_ident();
                let mut span = name.span;
                let generics = if self.at(Lt) {
                    let generics = self.parse_type_args();
                    span = span.join(self.prev_span());
                    generics
                } else {
                    Vec::new()
                };
                TypeExpr {
                    span,
                    kind: TypeExprKind::Path { name, generics },
                }
            }
            LParen => {
                let open = self.bump().span;
                let mut elems = Vec::new();
                loop {
                    if self.at(RParen) {
                        self.bump();
                        break;
                    }
                    if self.at(Eof) {
                        self.error_expected("`)`");
                        break;
                    }
                    let before = self.pos;
                    elems.push(self.parse_type());
                    if self.eat(Comma).is_none() && !self.at(RParen) {
                        self.error_expected("`,` or `)`");
                        self.skip_until(&[Comma, RParen]);
                        self.eat(Comma);
                    }
                    if self.pos == before {
                        self.bump();
                    }
                }
                TypeExpr {
                    span: open.join(self.prev_span()),
                    kind: TypeExprKind::Tuple(elems),
                }
            }
            Amp => {
                let amp = self.bump().span;
                let mutable = self.eat(Mut).is_some();
                let inner = self.parse_type();
                TypeExpr {
                    span: amp.join(inner.span),
                    kind: TypeExprKind::Ref {
                        mutable,
                        inner: Box::new(inner),
                    },
                }
            }
            Fn => {
                let fn_span = self.bump().span;
                self.expect(LParen);
                let mut params = Vec::new();
                loop {
                    if self.at(RParen) {
                        self.bump();
                        break;
                    }
                    if self.at(Eof) {
                        self.error_expected("`)`");
                        break;
                    }
                    let before = self.pos;
                    params.push(self.parse_type());
                    if self.eat(Comma).is_none() && !self.at(RParen) {
                        self.error_expected("`,` or `)`");
                        self.skip_until(&[Comma, RParen]);
                        self.eat(Comma);
                    }
                    if self.pos == before {
                        self.bump();
                    }
                }
                let ret = if self.eat(Arrow).is_some() {
                    Some(Box::new(self.parse_type()))
                } else {
                    None
                };
                TypeExpr {
                    span: fn_span.join(self.prev_span()),
                    kind: TypeExprKind::Fn { params, ret },
                }
            }
            _ => {
                let found = describe(self.peek());
                self.error("E0205", start, format!("expected a type, found {found}"));
                TypeExpr {
                    span: start,
                    kind: TypeExprKind::Error,
                }
            }
        }
    }

    fn parse_type_args(&mut self) -> Vec<TypeExpr> {
        self.bump(); // `<`
        let mut args = Vec::new();
        loop {
            if self.at(Gt) {
                self.bump();
                break;
            }
            if self.at(Eof) {
                self.error_expected("`>`");
                break;
            }
            let before = self.pos;
            args.push(self.parse_type());
            if self.eat(Comma).is_none() && !self.at(Gt) {
                self.error_expected("`,` or `>`");
                self.skip_until(&[Comma, Gt]);
                self.eat(Comma);
            }
            if self.pos == before {
                self.bump();
            }
        }
        args
    }

    // -- blocks and statements ------------------------------------------------

    fn parse_block(&mut self) -> Block {
        let start = self.peek_span();
        if !self.expect(LBrace) {
            return Block {
                statements: Vec::new(),
                tail: None,
                span: start,
            };
        }
        let mut statements = Vec::new();
        let mut tail = None;
        loop {
            if self.at(RBrace) {
                self.bump();
                break;
            }
            if self.at(Eof) {
                self.error("E0202", start, "unclosed `{`");
                break;
            }
            let before = self.pos;
            if self.at(Let) {
                statements.push(Stmt::Let(self.parse_let()));
            } else if self.at_print() {
                statements.push(Stmt::Print(self.parse_print()));
            } else {
                let expr = self.parse_expr();
                if let Some(op) = compound_op(self.peek()) {
                    statements.push(self.desugar_compound_assign(expr, op));
                } else if self.eat(Eq).is_some() {
                    // `place = value;` - the target is validated later.
                    let value = self.parse_expr();
                    self.expect(Semi);
                    let span = expr.span.join(self.prev_span());
                    statements.push(Stmt::Assign(AssignStmt {
                        target: expr,
                        value,
                        span,
                    }));
                } else if self.eat(Semi).is_some() {
                    statements.push(Stmt::Expr(expr));
                } else if self.at(RBrace) {
                    tail = Some(Box::new(expr));
                } else {
                    self.error_expected("`;` or `}`");
                    self.skip_until(&[Semi, RBrace]);
                    if self.eat(Semi).is_some() {
                        statements.push(Stmt::Expr(expr));
                    }
                }
            }
            if self.pos == before {
                self.bump();
            }
        }
        Block {
            span: start.join(self.prev_span()),
            statements,
            tail,
        }
    }

    fn peek_at(&self, offset: usize) -> TokenKind {
        self.tokens
            .get(self.pos + offset)
            .map_or(Eof, |token| token.kind)
    }

    /// `print(...)` / `println(...)` at statement start are builtin output
    /// statements. Without `(` they are ordinary identifiers.
    fn at_print(&self) -> bool {
        self.peek() == TokenKind::Ident
            && self.peek_at(1) == LParen
            && matches!(self.text(self.tokens[self.pos]), "print" | "println")
    }

    fn parse_print(&mut self) -> PrintStmt {
        let name = self.bump();
        let newline = self.text(name) == "println";
        self.expect(LParen);
        let value = self.parse_expr();
        self.expect(RParen);
        self.expect(Semi);
        PrintStmt {
            newline,
            value,
            span: name.span.join(self.prev_span()),
        }
    }

    fn parse_let(&mut self) -> LetStmt {
        let start = self.bump().span;
        let mutable = self.eat(Mut).is_some();
        let name = self.expect_ident();
        let ty = if self.eat(Colon).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        let init = if self.eat(Eq).is_some() {
            self.parse_expr()
        } else {
            self.error_expected("`=`");
            Expr {
                kind: ExprKind::Error,
                span: self.peek_span(),
            }
        };
        self.expect(Semi);
        LetStmt {
            span: start.join(self.prev_span()),
            mutable,
            name,
            ty,
            init,
        }
    }

    // -- expressions -----------------------------------------------------------

    fn parse_expr(&mut self) -> Expr {
        match self.peek() {
            If => self.parse_if(),
            Match => self.parse_match(),
            While => self.parse_while(),
            For => self.parse_for(),
            Loop => self.parse_loop(),
            Return => self.parse_return(),
            Break => {
                let token = self.bump();
                Expr {
                    kind: ExprKind::Break,
                    span: token.span,
                }
            }
            Continue => {
                let token = self.bump();
                Expr {
                    kind: ExprKind::Continue,
                    span: token.span,
                }
            }
            _ => self.parse_binary(0),
        }
    }

    fn parse_expr_no_struct(&mut self) -> Expr {
        let saved = self.restrict_struct;
        self.restrict_struct = true;
        let expr = self.parse_expr();
        self.restrict_struct = saved;
        expr
    }

    fn parse_binary(&mut self, min_bp: u8) -> Expr {
        let mut lhs = self.parse_unary();
        while let Some((op, left_bp, right_bp)) = binary_op(self.peek()) {
            if left_bp < min_bp {
                break;
            }
            self.bump();
            let rhs = self.parse_binary(right_bp);
            let span = lhs.span.join(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }
        lhs
    }

    fn parse_unary(&mut self) -> Expr {
        match self.peek() {
            Minus | Bang => {
                let token = self.bump();
                let op = if token.kind == Minus {
                    UnaryOp::Neg
                } else {
                    UnaryOp::Not
                };
                let operand = self.parse_deref_chain();
                Expr {
                    span: token.span.join(operand.span),
                    kind: ExprKind::Unary {
                        op,
                        operand: Box::new(operand),
                    },
                }
            }
            Amp => {
                let amp = self.bump().span;
                let mutable = self.eat(Mut).is_some();
                let operand = self.parse_deref_chain();
                Expr {
                    span: amp.join(operand.span),
                    kind: ExprKind::Unary {
                        op: if mutable {
                            UnaryOp::RefMut
                        } else {
                            UnaryOp::Ref
                        },
                        operand: Box::new(operand),
                    },
                }
            }
            _ => self.parse_deref_chain(),
        }
    }

    /// `{ "*" } postfix_expr`: dereference chains bind tighter than the other
    /// prefix operators.
    fn parse_deref_chain(&mut self) -> Expr {
        let mut stars = Vec::new();
        while self.at(Star) {
            stars.push(self.bump().span);
        }
        let mut expr = self.parse_postfix();
        for star in stars.into_iter().rev() {
            let span = star.join(expr.span);
            expr = Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Deref,
                    operand: Box::new(expr),
                },
                span,
            };
        }
        expr
    }

    fn parse_postfix(&mut self) -> Expr {
        let mut expr = self.parse_primary();
        loop {
            match self.peek() {
                LParen => {
                    let args = self.parse_args();
                    let span = expr.span.join(self.prev_span());
                    expr = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(expr),
                            args,
                        },
                        span,
                    };
                }
                Dot => {
                    self.bump();
                    let field = self.expect_ident();
                    let span = expr.span.join(field.span);
                    expr = Expr {
                        kind: ExprKind::Field {
                            base: Box::new(expr),
                            field,
                        },
                        span,
                    };
                }
                _ => break,
            }
        }
        expr
    }

    fn parse_args(&mut self) -> Vec<Expr> {
        self.bump(); // `(`
        let mut args = Vec::new();
        loop {
            if self.at(RParen) {
                self.bump();
                break;
            }
            if self.at(Eof) {
                self.error_expected("`)`");
                break;
            }
            let before = self.pos;
            args.push(self.parse_expr());
            if self.eat(Comma).is_none() && !self.at(RParen) {
                self.error_expected("`,` or `)`");
                self.skip_until(&[Comma, RParen]);
                self.eat(Comma);
            }
            if self.pos == before {
                self.bump();
            }
        }
        args
    }

    fn parse_primary(&mut self) -> Expr {
        let span = self.peek_span();
        match self.peek() {
            Int => {
                let token = self.bump();
                match self.parse_int(token) {
                    Some(value) => Expr {
                        kind: ExprKind::Int { value },
                        span: token.span,
                    },
                    None => Expr {
                        kind: ExprKind::Error,
                        span: token.span,
                    },
                }
            }
            Str => {
                let token = self.bump();
                let value = unescape(self.text(token));
                self.interpolate(value, token.span)
            }
            True | False => {
                let token = self.bump();
                Expr {
                    kind: ExprKind::Bool {
                        value: token.kind == True,
                    },
                    span: token.span,
                }
            }
            TokenKind::Ident => {
                // `to_string(expr)` is a builtin conversion (reserved in call
                // position).
                if self.text(self.tokens[self.pos]) == "to_string" && self.peek_at(1) == LParen {
                    let start = self.bump().span;
                    self.bump(); // `(`
                    let inner = self.parse_expr();
                    self.expect(RParen);
                    let span = start.join(self.prev_span());
                    Expr {
                        kind: ExprKind::ToText(Box::new(inner)),
                        span,
                    }
                } else if self.text(self.tokens[self.pos]) == "input"
                    && self.peek_at(1) == LParen
                    && self.peek_at(2) == RParen
                {
                    let start = self.bump().span;
                    self.bump(); // `(`
                    let end = self.bump().span; // `)`
                    Expr {
                        kind: ExprKind::Input,
                        span: start.join(end),
                    }
                } else {
                    self.parse_path_or_struct()
                }
            }
            LParen => self.parse_paren_expr(),
            LBrace => {
                let block = self.parse_block();
                Expr {
                    span: block.span,
                    kind: ExprKind::Block(block),
                }
            }
            _ => {
                let found = describe(self.peek());
                self.error(
                    "E0203",
                    span,
                    format!("expected an expression, found {found}"),
                );
                Expr {
                    kind: ExprKind::Error,
                    span,
                }
            }
        }
    }

    /// Desugars string interpolation: `"a {x} b"` becomes
    /// `"a " + to_string(x) + " b"`. `{{` and `}}` are literal braces. A hole
    /// is a single identifier or a dotted field path; anything else in a hole
    /// is an error (`E0207`) rather than a guess.
    fn interpolate(&mut self, value: String, span: Span) -> Expr {
        let chars: Vec<char> = value.chars().collect();
        let mut parts: Vec<Expr> = Vec::new();
        let mut literal = String::new();
        let mut index = 0;
        let mut interpolated = false;
        while index < chars.len() {
            match chars[index] {
                '{' if chars.get(index + 1) == Some(&'{') => {
                    interpolated = true;
                    literal.push('{');
                    index += 2;
                }
                '}' if chars.get(index + 1) == Some(&'}') => {
                    interpolated = true;
                    literal.push('}');
                    index += 2;
                }
                '{' => {
                    let start = index + 1;
                    let mut end = start;
                    while end < chars.len() && chars[end] != '}' {
                        end += 1;
                    }
                    if end >= chars.len() {
                        self.error(
                            "E0207",
                            span,
                            "unterminated interpolation hole: expected `}`",
                        );
                        break;
                    }
                    let hole: String = chars[start..end].iter().collect();
                    match hole_expr(&hole, span) {
                        Some(inner) => {
                            interpolated = true;
                            if !literal.is_empty() {
                                parts.push(Expr {
                                    kind: ExprKind::Str {
                                        value: std::mem::take(&mut literal),
                                    },
                                    span,
                                });
                            }
                            parts.push(Expr {
                                kind: ExprKind::ToText(Box::new(inner)),
                                span,
                            });
                        }
                        None => {
                            self.error(
                                "E0207",
                                span,
                                format!(
                                    "invalid interpolation `{{{hole}}}`: use a name like `{{value}}` or `{{value.field}}`"
                                ),
                            );
                        }
                    }
                    index = end + 1;
                }
                other => {
                    literal.push(other);
                    index += 1;
                }
            }
        }
        if !interpolated {
            return Expr {
                kind: ExprKind::Str { value },
                span,
            };
        }
        if !literal.is_empty() {
            parts.push(Expr {
                kind: ExprKind::Str { value: literal },
                span,
            });
        }
        let mut iter = parts.into_iter();
        let first = iter.next().unwrap_or(Expr {
            kind: ExprKind::Str {
                value: String::new(),
            },
            span,
        });
        iter.fold(first, |lhs, rhs| {
            let span = lhs.span.join(rhs.span);
            Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            }
        })
    }

    fn parse_path_or_struct(&mut self) -> Expr {
        let path = self.parse_path();
        if self.at(LBrace) && !self.restrict_struct {
            let fields = self.parse_field_inits();
            let span = path.span.join(self.prev_span());
            Expr {
                kind: ExprKind::Struct { path, fields },
                span,
            }
        } else {
            let span = path.span;
            Expr {
                kind: ExprKind::Path(path),
                span,
            }
        }
    }

    fn parse_field_inits(&mut self) -> Vec<FieldInit> {
        self.bump(); // `{`
        let mut fields = Vec::new();
        loop {
            if self.at(RBrace) {
                self.bump();
                break;
            }
            if self.at(Eof) {
                self.error_expected("`}`");
                break;
            }
            let before = self.pos;
            let name = self.expect_ident();
            self.expect(Colon);
            let value = self.parse_expr();
            fields.push(FieldInit {
                span: name.span.join(value.span),
                name,
                value,
            });
            if self.eat(Comma).is_none() && !self.at(RBrace) {
                self.error_expected("`,` or `}`");
                self.skip_until(&[Comma, RBrace]);
                self.eat(Comma);
            }
            if self.pos == before {
                self.bump();
            }
        }
        fields
    }

    fn parse_paren_expr(&mut self) -> Expr {
        let open = self.bump().span;
        let saved = self.restrict_struct;
        self.restrict_struct = false;
        let mut elems = Vec::new();
        let mut trailing_comma = false;
        loop {
            if self.at(RParen) {
                self.bump();
                break;
            }
            if self.at(Eof) {
                self.error_expected("`)`");
                break;
            }
            let before = self.pos;
            elems.push(self.parse_expr());
            trailing_comma = self.eat(Comma).is_some();
            if !trailing_comma && !self.at(RParen) {
                self.error_expected("`,` or `)`");
                self.skip_until(&[Comma, RParen]);
                trailing_comma = self.eat(Comma).is_some();
            }
            if self.pos == before {
                self.bump();
            }
        }
        self.restrict_struct = saved;
        let span = open.join(self.prev_span());
        match elems.len() {
            0 => Expr {
                kind: ExprKind::Tuple(Vec::new()),
                span,
            },
            1 if !trailing_comma => elems.pop().expect("checked length"),
            _ => Expr {
                kind: ExprKind::Tuple(elems),
                span,
            },
        }
    }

    fn parse_if(&mut self) -> Expr {
        let start = self.bump().span;
        if self.eat(Let).is_some() {
            return self.parse_if_let(start);
        }
        let cond = self.parse_expr_no_struct();
        let then_block = self.parse_block();
        let else_branch = self.parse_else_branch();
        let end = else_branch
            .as_ref()
            .map_or(then_block.span, |branch| branch.span);
        Expr {
            kind: ExprKind::If {
                cond: Box::new(cond),
                then_block,
                else_branch,
            },
            span: start.join(end),
        }
    }

    fn parse_else_branch(&mut self) -> Option<Box<Expr>> {
        self.eat(Else)?;
        if self.at(If) {
            Some(Box::new(self.parse_if()))
        } else if self.at(LBrace) {
            let block = self.parse_block();
            Some(Box::new(Expr {
                span: block.span,
                kind: ExprKind::Block(block),
            }))
        } else {
            self.error_expected("`if` or `{`");
            None
        }
    }

    /// `if let PAT = expr { .. } [else ..]` desugars to a two-arm `match`
    /// (the wildcard arm is the `else`, or `()`).
    fn parse_if_let(&mut self, start: Span) -> Expr {
        let pattern = self.parse_pattern();
        self.expect(Eq);
        let scrutinee = self.parse_expr_no_struct();
        let then_block = self.parse_block();
        let then_span = then_block.span;
        let else_branch = self.parse_else_branch();
        let end = else_branch.as_ref().map_or(then_span, |branch| branch.span);

        let then_arm = MatchArm {
            span: pattern.span.join(then_span),
            pattern,
            body: Expr {
                span: then_span,
                kind: ExprKind::Block(then_block),
            },
        };
        let wildcard = Pattern {
            span: start,
            kind: PatternKind::Wildcard,
        };
        let else_body = else_branch.map_or_else(
            || Expr {
                span: start,
                kind: ExprKind::Tuple(Vec::new()),
            },
            |branch| *branch,
        );
        let else_arm = MatchArm {
            span: wildcard.span.join(else_body.span),
            pattern: wildcard,
            body: else_body,
        };
        Expr {
            kind: ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms: vec![then_arm, else_arm],
            },
            span: start.join(end),
        }
    }

    fn parse_match(&mut self) -> Expr {
        let start = self.bump().span;
        let scrutinee = self.parse_expr_no_struct();
        let mut arms = Vec::new();
        if self.eat(LBrace).is_some() {
            loop {
                if self.at(RBrace) {
                    self.bump();
                    break;
                }
                if self.at(Eof) {
                    self.error_expected("`}`");
                    break;
                }
                let before = self.pos;
                let pattern = self.parse_pattern();
                self.expect(FatArrow);
                let body = self.parse_expr();
                arms.push(MatchArm {
                    span: pattern.span.join(body.span),
                    pattern,
                    body,
                });
                if self.eat(Comma).is_none() && !self.at(RBrace) {
                    self.error_expected("`,` or `}`");
                    self.skip_until(&[Comma, RBrace]);
                    self.eat(Comma);
                }
                if self.pos == before {
                    self.bump();
                }
            }
        } else {
            self.error_expected("`{`");
        }
        Expr {
            kind: ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms,
            },
            span: start.join(self.prev_span()),
        }
    }

    fn parse_while(&mut self) -> Expr {
        let start = self.bump().span;
        if self.eat(Let).is_some() {
            return self.parse_while_let(start);
        }
        let cond = self.parse_expr_no_struct();
        let body = self.parse_block();
        let span = start.join(body.span);
        Expr {
            kind: ExprKind::While {
                cond: Box::new(cond),
                body,
            },
            span,
        }
    }

    /// `while let PAT = expr { body }` desugars to
    /// `while true { match expr { PAT => body, _ => break } }`.
    fn parse_while_let(&mut self, start: Span) -> Expr {
        let pattern = self.parse_pattern();
        self.expect(Eq);
        let scrutinee = self.parse_expr_no_struct();
        let body = self.parse_block();
        let body_span = body.span;
        let span = start.join(body_span);

        let wildcard = Pattern {
            span: start,
            kind: PatternKind::Wildcard,
        };
        let arms = vec![
            MatchArm {
                span: pattern.span.join(body_span),
                pattern,
                body: Expr {
                    span: body_span,
                    kind: ExprKind::Block(body),
                },
            },
            MatchArm {
                span: start,
                pattern: wildcard,
                body: Expr {
                    span: start,
                    kind: ExprKind::Break,
                },
            },
        ];
        let match_expr = Expr {
            span,
            kind: ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms,
            },
        };
        let cond = Expr {
            span: start,
            kind: ExprKind::Bool { value: true },
        };
        Expr {
            kind: ExprKind::While {
                cond: Box::new(cond),
                body: Block {
                    statements: Vec::new(),
                    tail: Some(Box::new(match_expr)),
                    span,
                },
            },
            span,
        }
    }

    fn parse_for(&mut self) -> Expr {
        let start = self.bump().span;
        let binding = self.expect_ident();
        self.expect(In);
        let range_start = self.parse_expr();
        let inclusive = if self.eat(DotDotEq).is_some() {
            true
        } else {
            self.expect(DotDot);
            false
        };
        // The range end is followed by the body block: no struct literal.
        let range_end = self.parse_expr_no_struct();
        let body = self.parse_block();
        let span = start.join(body.span);
        Expr {
            kind: ExprKind::For {
                binding,
                start: Box::new(range_start),
                end: Box::new(range_end),
                inclusive,
                body,
            },
            span,
        }
    }

    /// `loop { .. }` desugars to `while true { .. }`; `break`/`continue`
    /// semantics are identical.
    fn parse_loop(&mut self) -> Expr {
        let start = self.bump().span;
        let body = self.parse_block();
        let span = start.join(body.span);
        let cond = Expr {
            span: start,
            kind: ExprKind::Bool { value: true },
        };
        Expr {
            kind: ExprKind::While {
                cond: Box::new(cond),
                body,
            },
            span,
        }
    }

    fn fresh_name(&mut self) -> String {
        let name = format!("#desugar{}", self.gensym);
        self.gensym += 1;
        name
    }

    /// `place op= value;` desugars to
    /// `{ let #tmp = value; place = place op #tmp; }`.
    ///
    /// The hygienic temporary (the lexer cannot produce `#`) makes the
    /// right-hand side evaluate exactly once, before the target is read.
    fn desugar_compound_assign(&mut self, target: Expr, op: BinaryOp) -> Stmt {
        let op_token = self.bump();
        let value = self.parse_expr();
        self.expect(Semi);
        let span = target.span.join(self.prev_span());
        let value_span = value.span;

        let tmp_name = self.fresh_name();
        let tmp_ident = Ident {
            name: tmp_name,
            span: op_token.span,
        };
        let tmp_expr = Expr {
            kind: ExprKind::Path(Path {
                segments: vec![tmp_ident.clone()],
                generic_args: Vec::new(),
                span: op_token.span,
            }),
            span: op_token.span,
        };
        let read_target = target.clone();
        let binary_span = read_target.span.join(value_span);
        let binary = Expr {
            kind: ExprKind::Binary {
                op,
                lhs: Box::new(read_target),
                rhs: Box::new(tmp_expr),
            },
            span: binary_span,
        };
        let assign = AssignStmt {
            target,
            value: binary,
            span,
        };
        let let_stmt = LetStmt {
            mutable: false,
            name: tmp_ident,
            ty: None,
            init: value,
            span: value_span,
        };
        let block = Block {
            statements: vec![Stmt::Let(let_stmt), Stmt::Assign(assign)],
            tail: None,
            span,
        };
        Stmt::Expr(Expr {
            kind: ExprKind::Block(block),
            span,
        })
    }

    fn parse_return(&mut self) -> Expr {
        let start = self.bump().span;
        let value = if self.starts_expr() {
            Some(Box::new(self.parse_expr()))
        } else {
            None
        };
        Expr {
            kind: ExprKind::Return(value),
            span: start.join(self.prev_span()),
        }
    }

    fn starts_expr(&self) -> bool {
        matches!(
            self.peek(),
            Int | Str
                | True
                | False
                | TokenKind::Ident
                | LParen
                | LBrace
                | Minus
                | Bang
                | Amp
                | If
                | Match
                | While
                | For
                | Loop
                | Return
                | Break
                | Continue
        )
    }

    // -- patterns --------------------------------------------------------------

    fn parse_pattern(&mut self) -> Pattern {
        let span = self.peek_span();
        match self.peek() {
            TokenKind::Ident => {
                let path = self.parse_path();
                if self.eat(LParen).is_some() {
                    let args = self.parse_pattern_list(RParen);
                    Pattern {
                        span: path.span.join(self.prev_span()),
                        kind: PatternKind::Path {
                            path,
                            args: Some(args),
                        },
                    }
                } else if path.segments.len() == 1 && path.segments[0].name == "_" {
                    Pattern {
                        span: path.span,
                        kind: PatternKind::Wildcard,
                    }
                } else {
                    Pattern {
                        span: path.span,
                        kind: PatternKind::Path { path, args: None },
                    }
                }
            }
            Int => {
                let token = self.bump();
                match self.parse_int(token) {
                    Some(value) => Pattern {
                        span: token.span,
                        kind: PatternKind::Int { value },
                    },
                    None => Pattern {
                        span: token.span,
                        kind: PatternKind::Error,
                    },
                }
            }
            True | False => {
                let token = self.bump();
                Pattern {
                    span: token.span,
                    kind: PatternKind::Bool {
                        value: token.kind == True,
                    },
                }
            }
            LParen => {
                let open = self.bump().span;
                let items = self.parse_pattern_list(RParen);
                Pattern {
                    span: open.join(self.prev_span()),
                    kind: PatternKind::Tuple(items),
                }
            }
            _ => {
                let found = describe(self.peek());
                self.error("E0206", span, format!("expected a pattern, found {found}"));
                Pattern {
                    span,
                    kind: PatternKind::Error,
                }
            }
        }
    }

    /// Parses patterns until `close` (which is consumed). The opening
    /// delimiter has already been consumed.
    fn parse_pattern_list(&mut self, close: TokenKind) -> Vec<Pattern> {
        let mut items = Vec::new();
        loop {
            if self.at(close) {
                self.bump();
                break;
            }
            if self.at(Eof) {
                self.error_expected(describe(close));
                break;
            }
            let before = self.pos;
            items.push(self.parse_pattern());
            if self.eat(Comma).is_none() && !self.at(close) {
                self.error_expected(&format!("`,` or {}", describe(close)));
                self.skip_until(&[Comma, close]);
                self.eat(Comma);
            }
            if self.pos == before {
                self.bump();
            }
        }
        items
    }

    // -- literals ----------------------------------------------------------------

    fn parse_int(&mut self, token: Token) -> Option<i64> {
        let raw = self.text(token);
        let digits: String = raw.chars().filter(|c| *c != '_').collect();
        match digits.parse::<i64>() {
            Ok(value) => Some(value),
            Err(_) => {
                self.error(
                    "E0201",
                    token.span,
                    format!("integer literal `{raw}` is out of range for `Int` (i64)"),
                );
                None
            }
        }
    }
}

fn is_item_start(kind: TokenKind) -> bool {
    matches!(
        kind,
        Mod | Use | Fn | Struct | Enum | Type | Const | Theorem
    )
}

/// Parses an interpolation hole (`name` or `name.field.field`) into an
/// expression. Returns `None` for anything else.
fn hole_expr(hole: &str, span: Span) -> Option<Expr> {
    let mut segments = hole.split('.');
    let first = segments.next()?;
    if !is_hole_ident(first) {
        return None;
    }
    let mut expr = Expr {
        kind: ExprKind::Path(Path {
            segments: vec![Ident {
                name: first.to_string(),
                span,
            }],
            generic_args: Vec::new(),
            span,
        }),
        span,
    };
    for segment in segments {
        if !is_hole_ident(segment) {
            return None;
        }
        expr = Expr {
            kind: ExprKind::Field {
                base: Box::new(expr),
                field: Ident {
                    name: segment.to_string(),
                    span,
                },
            },
            span,
        };
    }
    Some(expr)
}

fn is_hole_ident(text: &str) -> bool {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) if first == '_' || unicode_ident::is_xid_start(first) => {}
        _ => return false,
    }
    chars.all(unicode_ident::is_xid_continue)
}

/// Pratt binding powers `(left, right)`; left-associative operators use
/// `(n, n + 1)`. Precedence follows docs/GRAMMAR.md §4.
fn binary_op(kind: TokenKind) -> Option<(BinaryOp, u8, u8)> {
    Some(match kind {
        OrOr => (BinaryOp::Or, 1, 2),
        AndAnd => (BinaryOp::And, 2, 3),
        EqEq => (BinaryOp::Eq, 3, 4),
        NotEq => (BinaryOp::Ne, 3, 4),
        Lt => (BinaryOp::Lt, 3, 4),
        Le => (BinaryOp::Le, 3, 4),
        Gt => (BinaryOp::Gt, 3, 4),
        Ge => (BinaryOp::Ge, 3, 4),
        Plus => (BinaryOp::Add, 4, 5),
        Minus => (BinaryOp::Sub, 4, 5),
        Star => (BinaryOp::Mul, 5, 6),
        Slash => (BinaryOp::Div, 5, 6),
        Percent => (BinaryOp::Rem, 5, 6),
        _ => return None,
    })
}

/// The arithmetic operator behind a compound-assignment token.
fn compound_op(kind: TokenKind) -> Option<BinaryOp> {
    Some(match kind {
        PlusEq => BinaryOp::Add,
        MinusEq => BinaryOp::Sub,
        StarEq => BinaryOp::Mul,
        SlashEq => BinaryOp::Div,
        PercentEq => BinaryOp::Rem,
        _ => return None,
    })
}

/// Interprets the escapes accepted by the lexer. Invalid escapes have already
/// been diagnosed; they are preserved verbatim.
fn unescape(text: &str) -> String {
    let inner = text
        .strip_prefix('"')
        .and_then(|rest| rest.strip_suffix('"'))
        .unwrap_or(text);
    let mut out = String::new();
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some('r') => out.push('\r'),
            Some('\\') => out.push('\\'),
            Some('"') => out.push('"'),
            Some('0') => out.push('\0'),
            Some(other) => {
                out.push('\\');
                out.push(other);
            }
            None => out.push('\\'),
        }
    }
    out
}

/// Human description of a token kind, used in `expected ..., found ...`.
fn describe(kind: TokenKind) -> &'static str {
    match kind {
        TokenKind::Ident => "an identifier",
        Int => "an integer literal",
        Str => "a string literal",
        Fn => "`fn`",
        Let => "`let`",
        Mut => "`mut`",
        If => "`if`",
        Else => "`else`",
        Match => "`match`",
        While => "`while`",
        Return => "`return`",
        Break => "`break`",
        Continue => "`continue`",
        For => "`for`",
        In => "`in`",
        Loop => "`loop`",
        Struct => "`struct`",
        Enum => "`enum`",
        Type => "`type`",
        Const => "`const`",
        Theorem => "`theorem`",
        Requires => "`requires`",
        Ensures => "`ensures`",
        True => "`true`",
        False => "`false`",
        Mod => "`mod`",
        Use => "`use`",
        LParen => "`(`",
        RParen => "`)`",
        LBrace => "`{`",
        RBrace => "`}`",
        LBracket => "`[`",
        RBracket => "`]`",
        Comma => "`,`",
        Semi => "`;`",
        Colon => "`:`",
        ColonColon => "`::`",
        Dot => "`.`",
        DotDot => "`..`",
        DotDotEq => "`..=`",
        Arrow => "`->`",
        FatArrow => "`=>`",
        Plus => "`+`",
        PlusEq => "`+=`",
        Minus => "`-`",
        MinusEq => "`-=`",
        Star => "`*`",
        StarEq => "`*=`",
        Slash => "`/`",
        SlashEq => "`/=`",
        Percent => "`%`",
        PercentEq => "`%=`",
        Eq => "`=`",
        EqEq => "`==`",
        NotEq => "`!=`",
        Lt => "`<`",
        Le => "`<=`",
        Gt => "`>`",
        Ge => "`>=`",
        AndAnd => "`&&`",
        OrOr => "`||`",
        Bang => "`!`",
        Amp => "`&`",
        Eof => "end of file",
        Error => "an invalid token",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;

    fn parse_src(src: &str) -> ParseOutput {
        let lexed = lex(src);
        parse(src, &lexed.tokens)
    }

    fn parse_ok(src: &str) -> Program {
        let out = parse_src(src);
        assert!(
            out.diagnostics.is_empty(),
            "unexpected diagnostics for {src:?}: {:?}",
            out.diagnostics
        );
        out.program
    }

    fn parse_err(src: &str) -> Vec<Diag> {
        let out = parse_src(src);
        assert!(
            !out.diagnostics.is_empty(),
            "expected diagnostics for {src:?}"
        );
        out.diagnostics
    }

    fn only_fn(program: &Program) -> &FnDecl {
        match program.items.first() {
            Some(Item::Fn(f)) => f,
            other => panic!("expected a function, got {other:?}"),
        }
    }

    fn tail_expr(program: &Program) -> &Expr {
        only_fn(program)
            .body
            .tail
            .as_deref()
            .expect("expected a tail expression")
    }

    #[test]
    fn empty_program() {
        assert!(parse_ok("").items.is_empty());
    }

    #[test]
    fn function_declaration() {
        let program = parse_ok("fn add(a: Int, b: Int,) -> Int { a + b }");
        let f = only_fn(&program);
        assert_eq!(f.name.name, "add");
        assert_eq!(f.params.len(), 2);
        assert_eq!(f.params[0].name.name, "a");
        assert!(f.ret.is_some());
    }

    #[test]
    fn precedence_mul_binds_tighter_than_add() {
        let program = parse_ok("fn main() { 1 + 2 * 3 }");
        let ExprKind::Binary {
            op: BinaryOp::Add,
            rhs,
            ..
        } = &tail_expr(&program).kind
        else {
            panic!("expected add");
        };
        assert!(matches!(
            rhs.kind,
            ExprKind::Binary {
                op: BinaryOp::Mul,
                ..
            }
        ));
    }

    #[test]
    fn parentheses_override_precedence() {
        let program = parse_ok("fn main() { (1 + 2) * 3 }");
        let ExprKind::Binary {
            op: BinaryOp::Mul,
            lhs,
            ..
        } = &tail_expr(&program).kind
        else {
            panic!("expected mul");
        };
        assert!(matches!(
            lhs.kind,
            ExprKind::Binary {
                op: BinaryOp::Add,
                ..
            }
        ));
    }

    #[test]
    fn subtraction_is_left_associative() {
        let program = parse_ok("fn main() { 1 - 2 - 3 }");
        let ExprKind::Binary {
            op: BinaryOp::Sub,
            lhs,
            rhs,
        } = &tail_expr(&program).kind
        else {
            panic!("expected sub");
        };
        assert!(matches!(
            lhs.kind,
            ExprKind::Binary {
                op: BinaryOp::Sub,
                ..
            }
        ));
        assert!(matches!(rhs.kind, ExprKind::Int { value: 3 }));
    }

    #[test]
    fn logical_precedence() {
        // a || b && c parses as a || (b && c)
        let program = parse_ok("fn main() { a || b && c }");
        let ExprKind::Binary {
            op: BinaryOp::Or,
            rhs,
            ..
        } = &tail_expr(&program).kind
        else {
            panic!("expected or");
        };
        assert!(matches!(
            rhs.kind,
            ExprKind::Binary {
                op: BinaryOp::And,
                ..
            }
        ));
    }

    #[test]
    fn calls_and_field_access_chain() {
        let program = parse_ok("fn main() { f(1, 2,).x }");
        let ExprKind::Field { base, field } = &tail_expr(&program).kind else {
            panic!("expected field access");
        };
        assert_eq!(field.name, "x");
        let ExprKind::Call { args, .. } = &base.kind else {
            panic!("expected call");
        };
        assert_eq!(args.len(), 2);
    }

    #[test]
    fn let_statements() {
        let program = parse_ok("fn main() { let x = 1; let mut y: Int = 2; y }");
        let f = only_fn(&program);
        assert_eq!(f.body.statements.len(), 2);
        let Stmt::Let(first) = &f.body.statements[0] else {
            panic!("expected let");
        };
        assert!(!first.mutable);
        assert!(first.ty.is_none());
        let Stmt::Let(second) = &f.body.statements[1] else {
            panic!("expected let");
        };
        assert!(second.mutable);
        assert!(second.ty.is_some());
    }

    #[test]
    fn nested_blocks() {
        let program = parse_ok("fn main() { { 1; { 2 } } }");
        let ExprKind::Block(outer) = &tail_expr(&program).kind else {
            panic!("expected block");
        };
        assert_eq!(outer.statements.len(), 1);
        assert!(outer.tail.is_some());
    }

    #[test]
    fn if_else_without_struct_literal_confusion() {
        let program = parse_ok("fn main() { if x { 1 } else { 2 } }");
        let ExprKind::If {
            cond, else_branch, ..
        } = &tail_expr(&program).kind
        else {
            panic!("expected if");
        };
        assert!(matches!(cond.kind, ExprKind::Path(_)));
        assert!(else_branch.is_some());
    }

    #[test]
    fn struct_literal_allowed_in_let_initializer() {
        let program = parse_ok("fn main() { let a = Point { x: 1, y: 2 }; }");
        let f = only_fn(&program);
        let Stmt::Let(stmt) = &f.body.statements[0] else {
            panic!("expected let");
        };
        assert!(matches!(stmt.init.kind, ExprKind::Struct { .. }));
    }

    #[test]
    fn struct_literal_not_parsed_as_if_condition() {
        let out = parse_src("fn main() { if p { x: 1 } }");
        let program = out.program;
        let ExprKind::If { cond, .. } = &tail_expr(&program).kind else {
            panic!("expected if");
        };
        assert!(
            matches!(cond.kind, ExprKind::Path(_)),
            "condition must be a path, not a struct literal"
        );
        assert!(!out.diagnostics.is_empty());
    }

    #[test]
    fn match_arms_and_patterns() {
        let program =
            parse_ok("fn main() { match x { 0 => 1, Some(v) => v, (a, b) => a + b, _ => 3, } }");
        let ExprKind::Match { arms, .. } = &tail_expr(&program).kind else {
            panic!("expected match");
        };
        assert_eq!(arms.len(), 4);
        assert!(matches!(
            arms[0].pattern.kind,
            PatternKind::Int { value: 0 }
        ));
        assert!(matches!(
            arms[1].pattern.kind,
            PatternKind::Path { args: Some(_), .. }
        ));
        assert!(matches!(arms[2].pattern.kind, PatternKind::Tuple(_)));
        assert!(matches!(arms[3].pattern.kind, PatternKind::Wildcard));
    }

    #[test]
    fn while_loop() {
        let program = parse_ok("fn main() { while x > 0 { x - 1; } }");
        let ExprKind::While { body, .. } = &tail_expr(&program).kind else {
            panic!("expected while");
        };
        assert_eq!(body.statements.len(), 1);
    }

    #[test]
    fn truncated_sources_do_not_panic() {
        // Robustness: every prefix of a representative program (at char
        // boundaries) must lex and parse without panicking.
        let source = "enum E { A(Int), B } fn f(x: Int) -> Int requires x > 0 ensures result > x { \
            let mut y = x; for i in 0..3 { y += i; }; match E::A(y) { E::A(v) => v, _ => 0 } }";
        let lexed = lex("");
        let _ = parse("", &lexed.tokens);
        for (index, ch) in source.char_indices() {
            let end = index + ch.len_utf8();
            let lexed = lex(&source[..end]);
            let _ = parse(&source[..end], &lexed.tokens);
        }
        let lexed = lex(source);
        let _ = parse(source, &lexed.tokens);
    }

    #[test]
    fn interpolation_desugars_to_concatenation() {
        let program = parse_ok("fn main() { let s = \"hi {name}!\"; }");
        let f = only_fn(&program);
        let Stmt::Let(statement) = &f.body.statements[0] else {
            panic!("expected let");
        };
        assert!(
            matches!(
                statement.init.kind,
                ExprKind::Binary {
                    op: BinaryOp::Add,
                    ..
                }
            ),
            "{:?}",
            statement.init.kind
        );
        // Literal braces escape; a plain string is untouched.
        let program = parse_ok("fn main() { let s = \"{{}}\u{7d}\"; }");
        let _ = program;
        parse_err("fn main() { let s = \"hi {name\"; }");
        parse_err("fn main() { let s = \"hi {1}\u{7d}\"; }");
        parse_err("fn main() { let s = \"hi {}\u{7d}\"; }");
    }

    #[test]
    fn to_string_builtin() {
        let program = parse_ok("fn main() { let s = to_string(42); }");
        let f = only_fn(&program);
        let Stmt::Let(statement) = &f.body.statements[0] else {
            panic!("expected let");
        };
        assert!(matches!(statement.init.kind, ExprKind::ToText(_)));
    }

    #[test]
    fn input_expression() {
        let program = parse_ok("fn main() { let x = input(); }");
        let f = only_fn(&program);
        let Stmt::Let(statement) = &f.body.statements[0] else {
            panic!("expected let");
        };
        assert!(matches!(statement.init.kind, ExprKind::Input));
        // Without parentheses `input` is an ordinary identifier.
        let program = parse_ok("fn main() { input; }");
        let f = only_fn(&program);
        let Stmt::Expr(expr) = &f.body.statements[0] else {
            panic!("expected expr");
        };
        assert!(matches!(expr.kind, ExprKind::Path(_)));
    }

    #[test]
    fn print_statements() {
        let program = parse_ok("fn main() { print(1); println(true); }");
        let f = only_fn(&program);
        assert!(matches!(&f.body.statements[0], Stmt::Print(p) if !p.newline));
        assert!(matches!(&f.body.statements[1], Stmt::Print(p) if p.newline));

        // Without parentheses they are ordinary identifiers.
        let program = parse_ok("fn main() { print; }");
        let f = only_fn(&program);
        assert!(matches!(&f.body.statements[0], Stmt::Expr(_)));
    }

    #[test]
    fn for_loop_over_ranges() {
        let program = parse_ok("fn main() { for i in 0..n { i; } }");
        let ExprKind::For {
            binding,
            start,
            end,
            inclusive,
            body,
        } = &tail_expr(&program).kind
        else {
            panic!("expected for");
        };
        assert_eq!(binding.name, "i");
        assert!(!inclusive);
        assert!(matches!(start.kind, ExprKind::Int { value: 0 }));
        assert!(matches!(end.kind, ExprKind::Path(_)));
        assert_eq!(body.statements.len(), 1);

        let program = parse_ok("fn main() { for i in 1..=3 { } }");
        let ExprKind::For {
            inclusive, start, ..
        } = &tail_expr(&program).kind
        else {
            panic!("expected for");
        };
        assert!(inclusive);
        assert!(matches!(start.kind, ExprKind::Int { value: 1 }));
    }

    #[test]
    fn for_requires_a_range() {
        // Missing `..`.
        parse_err("fn main() { for i in 0 { }; }");
        // Missing `in`.
        parse_err("fn main() { for i 0..1 { }; }");
        // Missing body.
        parse_err("fn main() { for i in 0..1 }");
    }

    #[test]
    fn loop_desugars_to_while_true() {
        let program = parse_ok("fn main() { loop { break; } }");
        let ExprKind::While { cond, body } = &tail_expr(&program).kind else {
            panic!("expected while");
        };
        assert!(matches!(cond.kind, ExprKind::Bool { value: true }));
        assert_eq!(body.statements.len(), 1);
    }

    #[test]
    fn if_let_desugars_to_match() {
        let program = parse_ok("fn main() { if let Some(x) = opt { x; } else { 0; } }");
        let ExprKind::Match { arms, .. } = &tail_expr(&program).kind else {
            panic!("expected match");
        };
        assert_eq!(arms.len(), 2);
        assert!(matches!(
            arms[0].pattern.kind,
            PatternKind::Path { args: Some(_), .. }
        ));
        assert!(matches!(arms[1].pattern.kind, PatternKind::Wildcard));

        // Without `else` the wildcard arm is the unit value.
        let program = parse_ok("fn main() { if let Some(x) = opt { x; } }");
        let ExprKind::Match { arms, .. } = &tail_expr(&program).kind else {
            panic!("expected match");
        };
        assert!(matches!(arms[1].body.kind, ExprKind::Tuple(ref elems) if elems.is_empty()));
    }

    #[test]
    fn while_let_desugars_to_loop_match() {
        let program = parse_ok("fn main() { while let Some(x) = opt { x; } }");
        let ExprKind::While { body, .. } = &tail_expr(&program).kind else {
            panic!("expected while");
        };
        let tail = body.tail.as_deref().expect("match tail");
        let ExprKind::Match { arms, .. } = &tail.kind else {
            panic!("expected match");
        };
        assert_eq!(arms.len(), 2);
        assert!(matches!(arms[1].body.kind, ExprKind::Break));
    }

    #[test]
    fn compound_assignment_desugars_to_block() {
        let program = parse_ok("fn main() { let mut x = 1; x += 2; }");
        let f = only_fn(&program);
        let Stmt::Expr(expr) = &f.body.statements[1] else {
            panic!("expected expression statement");
        };
        let ExprKind::Block(block) = &expr.kind else {
            panic!("expected desugared block");
        };
        // `{ let #tmp = 2; x = x + #tmp; }`
        assert_eq!(block.statements.len(), 2);
        let Stmt::Let(tmp) = &block.statements[0] else {
            panic!("expected temporary binding");
        };
        assert!(tmp.name.name.starts_with('#'));
        let Stmt::Assign(assign) = &block.statements[1] else {
            panic!("expected assignment");
        };
        assert!(matches!(
            assign.value.kind,
            ExprKind::Binary {
                op: BinaryOp::Add,
                ..
            }
        ));
    }

    #[test]
    fn every_compound_operator_is_recognized() {
        for (source, expected) in [
            ("+= 1", BinaryOp::Add),
            ("-= 1", BinaryOp::Sub),
            ("*= 1", BinaryOp::Mul),
            ("/= 1", BinaryOp::Div),
            ("%= 1", BinaryOp::Rem),
        ] {
            let program = parse_ok(&format!("fn main() {{ let mut x = 2; x {source}; }}"));
            let Stmt::Expr(expr) = &only_fn(&program).body.statements[1] else {
                panic!("expected expression statement");
            };
            let ExprKind::Block(block) = &expr.kind else {
                panic!("expected desugared block");
            };
            let Stmt::Assign(assign) = &block.statements[1] else {
                panic!("expected assignment");
            };
            assert!(
                matches!(assign.value.kind, ExprKind::Binary { op, .. } if op == expected),
                "{source:?} did not desugar to {expected:?}"
            );
        }
    }

    #[test]
    fn type_annotations() {
        let program = parse_ok(
            "fn f(x: (Int, Bool), y: &mut Int, g: fn(Int) -> Bool) -> Option<Int> { g(1) }",
        );
        let f = only_fn(&program);
        assert!(matches!(f.params[0].ty.kind, TypeExprKind::Tuple(_)));
        assert!(matches!(
            f.params[1].ty.kind,
            TypeExprKind::Ref { mutable: true, .. }
        ));
        assert!(matches!(f.params[2].ty.kind, TypeExprKind::Fn { .. }));
        let Some(ret) = &f.ret else {
            panic!("expected return type");
        };
        let TypeExprKind::Path { name, generics } = &ret.kind else {
            panic!("expected path type");
        };
        assert_eq!(name.name, "Option");
        assert_eq!(generics.len(), 1);
    }

    #[test]
    fn item_declarations() {
        let program = parse_ok(
            "struct Point { x: Int, y: Int } \
             enum Option<T> { Some(T), None } \
             type Pair<A, B> = (A, B); \
             const ORIGIN: Point = Point { x: 0, y: 0 };",
        );
        assert_eq!(program.items.len(), 4);
    }

    #[test]
    fn modules_and_use() {
        let program = parse_ok("mod geometry; use geometry::area;");
        assert_eq!(program.items.len(), 2);
        let Item::Use(use_decl) = &program.items[1] else {
            panic!("expected use");
        };
        assert_eq!(use_decl.path.as_string(), "geometry::area");
    }

    #[test]
    fn theorem_with_proof_statements() {
        let program = parse_ok("theorem identity(A: prop): A -> A { intro a: A { exact a; } }");
        let Item::Theorem(theorem) = &program.items[0] else {
            panic!("expected theorem");
        };
        assert_eq!(theorem.name.name, "identity");
        assert_eq!(theorem.params.len(), 1);
        assert_eq!(theorem.proof.statements.len(), 1);
        let ProofStmt::Intro { body, .. } = &theorem.proof.statements[0] else {
            panic!("expected intro");
        };
        assert!(matches!(body.statements[0], ProofStmt::Exact { .. }));
    }

    #[test]
    fn return_with_and_without_value() {
        let program = parse_ok("fn main() { return; }");
        let f = only_fn(&program);
        let Stmt::Expr(expr) = &f.body.statements[0] else {
            panic!("expected expression statement");
        };
        assert!(matches!(expr.kind, ExprKind::Return(None)));

        let program = parse_ok("fn main() { return 1; }");
        let f = only_fn(&program);
        let Stmt::Expr(expr) = &f.body.statements[0] else {
            panic!("expected expression statement");
        };
        assert!(matches!(expr.kind, ExprKind::Return(Some(_))));
    }

    #[test]
    fn grouping_does_not_create_a_node() {
        let program = parse_ok("fn main() { (1) }");
        assert!(matches!(
            tail_expr(&program).kind,
            ExprKind::Int { value: 1 }
        ));
    }

    #[test]
    fn int_literal_overflow() {
        let diagnostics = parse_err("fn main() { 9223372036854775808 }");
        assert!(diagnostics.iter().any(|d| d.code == "E0201"));
    }

    #[test]
    fn spans_are_source_ranges() {
        let src = "fn main() { 1 }";
        let program = parse_ok(src);
        let expr = tail_expr(&program);
        assert_eq!(&src[expr.span.range()], "1");
    }

    #[test]
    fn unicode_spans() {
        let src = "fn main() { café }";
        let program = parse_ok(src);
        assert_eq!(&src[tail_expr(&program).span.range()], "café");
    }

    #[test]
    fn assignment_statements() {
        let program = parse_ok("fn main() { let mut x = 1; x = 2; }");
        let f = only_fn(&program);
        assert!(matches!(f.body.statements[1], Stmt::Assign(_)));
    }

    #[test]
    fn equality_remains_an_expression() {
        let program = parse_ok("fn main(c: Bool) { c == true; }");
        let f = only_fn(&program);
        assert!(matches!(f.body.statements[0], Stmt::Expr(_)));
    }

    #[test]
    fn missing_semicolon_reports_error() {
        let diagnostics = parse_err("fn main() { let x = 1 }");
        assert!(diagnostics.iter().any(|d| d.code == "E0202"));
    }

    #[test]
    fn missing_paren_reports_error() {
        let diagnostics = parse_err("fn main( { }");
        assert!(diagnostics.iter().any(|d| d.code == "E0202"));
    }

    #[test]
    fn missing_brace_reports_error() {
        let diagnostics = parse_err("fn main() { 1");
        assert!(diagnostics.iter().any(|d| d.code == "E0202"));
    }

    #[test]
    fn unexpected_token_in_expression() {
        let diagnostics = parse_err("fn main() { ; }");
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == "E0203" || d.code == "E0202")
        );
    }

    #[test]
    fn unexpected_eof() {
        assert!(!parse_err("fn main(").is_empty());
    }

    #[test]
    fn incomplete_declaration() {
        assert!(!parse_err("fn").is_empty());
    }

    #[test]
    fn multiple_errors_are_reported() {
        let diagnostics = parse_err("fn main() { let = 1; let y 2; }");
        assert!(
            diagnostics.len() >= 2,
            "expected several diagnostics, got {diagnostics:?}"
        );
    }
}
