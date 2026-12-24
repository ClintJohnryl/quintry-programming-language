//! The Quintry lexer.
//!
//! The lexer is total: any input produces a token stream ending in
//! [`TokenKind::Eof`], plus zero or more diagnostics. Recovery never stops at
//! the first bad token; the parser can rely on a complete stream.

use crate::diag::{Diag, Span};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TokenKind {
    // words
    Ident,
    Int,
    Str,
    // keywords
    Fn,
    Let,
    Mut,
    If,
    Else,
    Match,
    While,
    Return,
    Break,
    Continue,
    For,
    In,
    Loop,
    Struct,
    Enum,
    Type,
    Const,
    Theorem,
    Requires,
    Ensures,
    True,
    False,
    Mod,
    Use,
    // punctuation
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    ColonColon,
    Dot,
    DotDot,
    DotDotEq,
    Arrow,
    FatArrow,
    Plus,
    PlusEq,
    Minus,
    MinusEq,
    Star,
    StarEq,
    Slash,
    SlashEq,
    Percent,
    PercentEq,
    Eq,
    EqEq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
    AndAnd,
    OrOr,
    Bang,
    Amp,
    // sentinels
    Eof,
    Error,
}

impl TokenKind {
    /// Stable name used by the CLI and golden tests.
    pub fn name(self) -> &'static str {
        use TokenKind::*;
        match self {
            Ident => "Ident",
            Int => "Int",
            Str => "Str",
            Fn => "Fn",
            Let => "Let",
            Mut => "Mut",
            If => "If",
            Else => "Else",
            Match => "Match",
            While => "While",
            Return => "Return",
            Break => "Break",
            Continue => "Continue",
            For => "For",
            In => "In",
            Loop => "Loop",
            Struct => "Struct",
            Enum => "Enum",
            Type => "Type",
            Const => "Const",
            Theorem => "Theorem",
            Requires => "Requires",
            Ensures => "Ensures",
            True => "True",
            False => "False",
            Mod => "Mod",
            Use => "Use",
            LParen => "LParen",
            RParen => "RParen",
            LBrace => "LBrace",
            RBrace => "RBrace",
            LBracket => "LBracket",
            RBracket => "RBracket",
            Comma => "Comma",
            Semi => "Semi",
            Colon => "Colon",
            ColonColon => "ColonColon",
            Dot => "Dot",
            DotDot => "DotDot",
            DotDotEq => "DotDotEq",
            Arrow => "Arrow",
            FatArrow => "FatArrow",
            Plus => "Plus",
            PlusEq => "PlusEq",
            Minus => "Minus",
            MinusEq => "MinusEq",
            Star => "Star",
            StarEq => "StarEq",
            Slash => "Slash",
            SlashEq => "SlashEq",
            Percent => "Percent",
            PercentEq => "PercentEq",
            Eq => "Eq",
            EqEq => "EqEq",
            NotEq => "NotEq",
            Lt => "Lt",
            Le => "Le",
            Gt => "Gt",
            Ge => "Ge",
            AndAnd => "AndAnd",
            OrOr => "OrOr",
            Bang => "Bang",
            Amp => "Amp",
            Eof => "Eof",
            Error => "Error",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct LexOutput {
    pub tokens: Vec<Token>,
    pub diagnostics: Vec<Diag>,
}

pub fn lex(src: &str) -> LexOutput {
    Lexer {
        src,
        pos: 0,
        tokens: Vec::new(),
        diagnostics: Vec::new(),
    }
    .run()
}

struct Lexer<'src> {
    src: &'src str,
    pos: usize,
    tokens: Vec<Token>,
    diagnostics: Vec<Diag>,
}

impl<'src> Lexer<'src> {
    fn run(mut self) -> LexOutput {
        while let Some(c) = self.peek() {
            if c.is_whitespace() {
                self.bump();
            } else if c == '/' && self.peek_second() == Some('/') {
                self.skip_line_comment();
            } else if is_ident_start(c) {
                self.lex_ident();
            } else if c.is_ascii_digit() {
                self.lex_int();
            } else if c == '"' {
                self.lex_str();
            } else {
                self.lex_punct();
            }
        }
        self.tokens.push(Token {
            kind: TokenKind::Eof,
            span: Span::new(self.pos, self.pos),
        });
        LexOutput {
            tokens: self.tokens,
            diagnostics: self.diagnostics,
        }
    }

    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn peek_second(&self) -> Option<char> {
        let mut chars = self.src[self.pos..].chars();
        chars.next();
        chars.next()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        Some(c)
    }

    fn eat(&mut self, expected: char) -> bool {
        if self.peek() == Some(expected) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn push(&mut self, kind: TokenKind, start: usize) {
        self.tokens.push(Token {
            kind,
            span: Span::new(start, self.pos),
        });
    }

    fn skip_line_comment(&mut self) {
        while let Some(c) = self.peek() {
            if c == '\n' {
                break;
            }
            self.bump();
        }
    }

    fn lex_ident(&mut self) {
        let start = self.pos;
        self.bump();
        while let Some(c) = self.peek() {
            if !is_ident_continue(c) {
                break;
            }
            self.bump();
        }
        let text = &self.src[start..self.pos];
        let kind = keyword(text).unwrap_or(TokenKind::Ident);
        self.push(kind, start);
    }

    fn lex_int(&mut self) {
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() || c == '_' {
                self.bump();
            } else {
                break;
            }
        }
        let text = &self.src[start..self.pos];
        if !valid_int(text) {
            self.diagnostics.push(
                Diag::error(
                    "E0102",
                    Span::new(start, self.pos),
                    format!("invalid numeric literal `{text}`"),
                )
                .with_note("`_` must be surrounded by digits"),
            );
        }
        self.push(TokenKind::Int, start);
    }

    fn lex_str(&mut self) {
        let start = self.pos;
        self.bump(); // opening quote
        loop {
            match self.peek() {
                None | Some('\n') => {
                    self.unterminated_string(start);
                    return;
                }
                Some('"') => {
                    self.bump();
                    self.push(TokenKind::Str, start);
                    return;
                }
                Some('\\') => {
                    let esc_start = self.pos;
                    self.bump(); // backslash
                    match self.peek() {
                        Some('n' | 't' | 'r' | '\\' | '"' | '0') => {
                            self.bump();
                        }
                        None | Some('\n') => {
                            self.unterminated_string(start);
                            return;
                        }
                        Some(c) => {
                            self.bump();
                            self.diagnostics.push(
                                Diag::error(
                                    "E0104",
                                    Span::new(esc_start, self.pos),
                                    format!("unknown escape sequence `\\{c}`"),
                                )
                                .with_note("supported escapes: \\n \\t \\r \\\\ \\\" \\0"),
                            );
                        }
                    }
                }
                Some(_) => {
                    self.bump();
                }
            }
        }
    }

    fn unterminated_string(&mut self, start: usize) {
        let span = Span::new(start, self.pos);
        self.diagnostics.push(
            Diag::error("E0103", span, "unterminated string literal")
                .with_note("string literals cannot span lines"),
        );
        self.tokens.push(Token {
            kind: TokenKind::Error,
            span,
        });
    }

    fn lex_punct(&mut self) {
        let start = self.pos;
        let c = self.bump().expect("caller checked that input is not empty");
        let kind = match c {
            '(' => TokenKind::LParen,
            ')' => TokenKind::RParen,
            '{' => TokenKind::LBrace,
            '}' => TokenKind::RBrace,
            '[' => TokenKind::LBracket,
            ']' => TokenKind::RBracket,
            ',' => TokenKind::Comma,
            ';' => TokenKind::Semi,
            '.' => {
                if self.eat('.') {
                    if self.eat('=') {
                        TokenKind::DotDotEq
                    } else {
                        TokenKind::DotDot
                    }
                } else {
                    TokenKind::Dot
                }
            }
            '+' => {
                if self.eat('=') {
                    TokenKind::PlusEq
                } else {
                    TokenKind::Plus
                }
            }
            '*' => {
                if self.eat('=') {
                    TokenKind::StarEq
                } else {
                    TokenKind::Star
                }
            }
            '%' => {
                if self.eat('=') {
                    TokenKind::PercentEq
                } else {
                    TokenKind::Percent
                }
            }
            '/' => {
                if self.eat('=') {
                    TokenKind::SlashEq
                } else {
                    TokenKind::Slash
                }
            }
            ':' => {
                if self.eat(':') {
                    TokenKind::ColonColon
                } else {
                    TokenKind::Colon
                }
            }
            '-' => {
                if self.eat('>') {
                    TokenKind::Arrow
                } else if self.eat('=') {
                    TokenKind::MinusEq
                } else {
                    TokenKind::Minus
                }
            }
            '=' => {
                if self.eat('=') {
                    TokenKind::EqEq
                } else if self.eat('>') {
                    TokenKind::FatArrow
                } else {
                    TokenKind::Eq
                }
            }
            '!' => {
                if self.eat('=') {
                    TokenKind::NotEq
                } else {
                    TokenKind::Bang
                }
            }
            '<' => {
                if self.eat('=') {
                    TokenKind::Le
                } else {
                    TokenKind::Lt
                }
            }
            '>' => {
                if self.eat('=') {
                    TokenKind::Ge
                } else {
                    TokenKind::Gt
                }
            }
            '&' => {
                if self.eat('&') {
                    TokenKind::AndAnd
                } else {
                    TokenKind::Amp
                }
            }
            '|' => {
                if self.eat('|') {
                    TokenKind::OrOr
                } else {
                    self.diagnostics.push(
                        Diag::error(
                            "E0101",
                            Span::new(start, self.pos),
                            "unexpected character `|`",
                        )
                        .with_note("did you mean `||`?"),
                    );
                    self.push(TokenKind::Error, start);
                    return;
                }
            }
            _ => {
                self.diagnostics.push(Diag::error(
                    "E0101",
                    Span::new(start, self.pos),
                    format!("unexpected character `{c}`"),
                ));
                self.push(TokenKind::Error, start);
                return;
            }
        };
        self.push(kind, start);
    }
}

fn is_ident_start(c: char) -> bool {
    c == '_' || unicode_ident::is_xid_start(c)
}

fn is_ident_continue(c: char) -> bool {
    unicode_ident::is_xid_continue(c)
}

/// `_` must be surrounded by digits; the lexer only consumes digits and `_`.
fn valid_int(text: &str) -> bool {
    !text.is_empty() && !text.starts_with('_') && !text.ends_with('_') && !text.contains("__")
}

fn keyword(text: &str) -> Option<TokenKind> {
    use TokenKind::*;
    Some(match text {
        "fn" => Fn,
        "let" => Let,
        "mut" => Mut,
        "if" => If,
        "else" => Else,
        "match" => Match,
        "while" => While,
        "return" => Return,
        "break" => Break,
        "continue" => Continue,
        "for" => For,
        "in" => In,
        "loop" => Loop,
        "struct" => Struct,
        "enum" => Enum,
        "type" => Type,
        "const" => Const,
        "theorem" => Theorem,
        "requires" => Requires,
        "ensures" => Ensures,
        "true" => True,
        "false" => False,
        "mod" => Mod,
        "use" => Use,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<TokenKind> {
        lex(src).tokens.into_iter().map(|t| t.kind).collect()
    }

    fn texts(src: &str) -> Vec<&str> {
        lex(src)
            .tokens
            .into_iter()
            .map(|t| &src[t.span.range()])
            .collect()
    }

    #[test]
    fn empty_input_has_eof() {
        assert_eq!(kinds(""), vec![TokenKind::Eof]);
    }

    #[test]
    fn keywords_are_exact_matches() {
        assert_eq!(
            kinds("fn foo let"),
            vec![
                TokenKind::Fn,
                TokenKind::Ident,
                TokenKind::Let,
                TokenKind::Eof
            ]
        );
        assert_eq!(kinds("fnord"), vec![TokenKind::Ident, TokenKind::Eof]);
    }

    #[test]
    fn maximal_munch() {
        assert_eq!(
            kinds("&& & || :: : -> - => = == != ! <= < >= >"),
            vec![
                TokenKind::AndAnd,
                TokenKind::Amp,
                TokenKind::OrOr,
                TokenKind::ColonColon,
                TokenKind::Colon,
                TokenKind::Arrow,
                TokenKind::Minus,
                TokenKind::FatArrow,
                TokenKind::Eq,
                TokenKind::EqEq,
                TokenKind::NotEq,
                TokenKind::Bang,
                TokenKind::Le,
                TokenKind::Lt,
                TokenKind::Ge,
                TokenKind::Gt,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn ergonomic_tokens_use_maximal_munch() {
        assert_eq!(
            kinds("for i in 0..n loop 1..=m x += 1 x -= 1 x *= 2 x /= 2 x %= 2"),
            vec![
                TokenKind::For,
                TokenKind::Ident,
                TokenKind::In,
                TokenKind::Int,
                TokenKind::DotDot,
                TokenKind::Ident,
                TokenKind::Loop,
                TokenKind::Int,
                TokenKind::DotDotEq,
                TokenKind::Ident,
                TokenKind::Ident,
                TokenKind::PlusEq,
                TokenKind::Int,
                TokenKind::Ident,
                TokenKind::MinusEq,
                TokenKind::Int,
                TokenKind::Ident,
                TokenKind::StarEq,
                TokenKind::Int,
                TokenKind::Ident,
                TokenKind::SlashEq,
                TokenKind::Int,
                TokenKind::Ident,
                TokenKind::PercentEq,
                TokenKind::Int,
                TokenKind::Eof,
            ]
        );
        // `..` does not swallow a single dot, and `+` stays `+` alone.
        assert_eq!(
            kinds(". .. ..= + +="),
            vec![
                TokenKind::Dot,
                TokenKind::DotDot,
                TokenKind::DotDotEq,
                TokenKind::Plus,
                TokenKind::PlusEq,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn unicode_identifiers() {
        assert_eq!(texts("café _x1"), vec!["café", "_x1", ""]);
    }

    #[test]
    fn comments_are_skipped() {
        let src = "// hi @#$ \nlet x // tail";
        let out = lex(src);
        assert_eq!(
            out.tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![TokenKind::Let, TokenKind::Ident, TokenKind::Eof]
        );
        assert!(out.diagnostics.is_empty());
    }

    #[test]
    fn int_literals() {
        assert_eq!(
            kinds("0 42 1_000_000"),
            vec![
                TokenKind::Int,
                TokenKind::Int,
                TokenKind::Int,
                TokenKind::Eof
            ]
        );
    }

    #[test]
    fn malformed_int_reports_e0102() {
        let out = lex("1__2");
        assert_eq!(out.tokens[0].kind, TokenKind::Int);
        assert_eq!(out.diagnostics.len(), 1);
        assert_eq!(out.diagnostics[0].code, "E0102");
    }

    #[test]
    fn string_escapes() {
        assert_eq!(
            kinds(r#""a\n\t\\\"""#),
            vec![TokenKind::Str, TokenKind::Eof]
        );
    }

    #[test]
    fn unterminated_string_is_error_token() {
        let out = lex("\"abc");
        assert_eq!(out.tokens[0].kind, TokenKind::Error);
        assert_eq!(out.diagnostics[0].code, "E0103");
    }

    #[test]
    fn unknown_escape_reports_e0104_but_keeps_string() {
        let out = lex(r#""a\q""#);
        assert_eq!(out.tokens[0].kind, TokenKind::Str);
        assert_eq!(out.diagnostics[0].code, "E0104");
    }

    #[test]
    fn lexing_continues_after_errors() {
        let out = lex("@ let");
        assert_eq!(
            out.tokens.iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![TokenKind::Error, TokenKind::Let, TokenKind::Eof]
        );
    }
}
