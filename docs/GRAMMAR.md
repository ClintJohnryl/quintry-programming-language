# Quintry Grammar v0.1

**Status:** Finalized for the lexer milestone, 2026-12-23.
**Scope:** this document is authoritative for the initial grammar; it supersedes DESIGN.md §2.

## 1. Decisions

| Area | Decision | Rationale |
| --- | --- | --- |
| Block syntax | Braces and semicolons | Explicit delimiters are robust for generated code and tooling; approved by the project owner. |
| Block values | A block's value is its trailing expression, or `Unit` | Expression-oriented without giving up statements. |
| Casing | Keywords lowercase, primitive types capitalized (`Int`, `Bool`, `Unit`, `Never`, `Text`) | Visual separation of keywords from type names. |
| Comments | `//` line comments only in v0.1 | Smallest useful surface; block comments can be added with tests later. |
| Identifiers | Unicode `XID_Start`/`XID_Continue` plus `_` | Unicode-correct and standard; `unicode-ident` provides the tables. |
| `_` | An identifier, used as the wildcard pattern | One less token kind; the parser gives it meaning. |
| Integer literals | Decimal only, `_` allowed only between digits | Keeps the lexer honest; hex/binary/float syntax is deferred. |
| Literal ownership | The lexer stores raw text; the parser checks range (`i64`) | Lexing and value interpretation stay separate. |
| Negative numbers | Unary `-`, not part of the literal | One representation for numbers; `i64::MIN` needs care in the parser. |
| String literals | Double quotes, single line, escapes `\n \t \r \\ \" \0` | Enough for v0.1; `\u{...}`, raw strings, multi-line strings deferred. |
| Char literals | Deferred | No `Char` type in v0.1; `Text` covers strings. |
| Operators | Maximal munch; `&&` and `||` are single tokens | Standard lexing; note that a double borrow requires a space: `& &x`. |
| Modules | File-based: one `.q` file is one module; `mod name;` loads `name.q` next to the declaring file; `use path::item;` imports | Approved simple file-based system. |
| Entry point | `fn main()` with no parameters and `Unit` return | Approved convention. |
| Visibility | Everything is public in v0.1 | `pub` is deferred; no need to design it before there are users. |
| `result` | Contextual identifier in `ensures`, not a reserved keyword | Avoids reserving a very common variable name. |
| Struct literals | Allowed in expressions, but not as a bare `if`/`while`/`match` condition | Same ambiguity rule as Rust; documented now so the parser has a rule to follow. |
| Trailing commas | Permitted (not required) in every comma-separated list | Uniform rule; good diffs. |
| Attributes, macros | Deferred | Not needed for the first milestones. |

## 2. Lexical grammar

```ebnf
source     = { whitespace | comment | token } ;
whitespace = " " | "\t" | "\r" | "\n" | any Unicode whitespace ;
comment    = "//" { any char except "\n" } ;
```

The lexer emits an `Eof` token at the end of the source. `Span` is a byte range
`start..end` into the UTF-8 source. Line and column are 1-based; a column counts
Unicode scalar values from the start of the line (a tab counts as one column).

### Keywords (reserved)

```text
fn  let  mut  if  else  match  while  return  break  continue
struct  enum  type  const  theorem  requires  ensures
true  false  mod  use
```

`result` and `main` are *not* reserved.

### Identifiers

`ident_start = XID_Start | "_"`, `ident_continue = XID_Continue`.
A keyword is an identifier-shaped token that is reserved.

### Integer literals

```ebnf
int = digit { digit | "_" digit } ;
digit = "0" | ... | "9" ;
```

No sign, no float, no radix prefix. `_` must be surrounded by digits.

### String literals

```ebnf
string  = '"' { string_char | escape } '"' ;
escape  = "\\" ( "n" | "t" | "r" | "\\" | '"' | "0" ) ;
```

Strings cannot contain a raw newline in v0.1; an unterminated string is an
error token. The inferred type of a string literal is `Text`.

### Punctuation and operators

```text
( ) { } [ ] , ; : :: . -> =>
+ - * / % = == != < <= > >= && || ! &
```

`|` alone is not a token in v0.1 (error, with a hint toward `||`).

## 3. Syntactic grammar

```ebnf
program      = { item } EOF ;

item         = mod_decl | use_decl | fn_decl | struct_decl | enum_decl
             | type_decl | const_decl | theorem_decl ;

mod_decl     = "mod" IDENT ";" ;
use_decl     = "use" path ";" ;
path         = IDENT { "::" IDENT } ;

fn_decl      = "fn" IDENT [ generics ] "(" [ params ] ")" [ "->" type ]
               [ "requires" expr ] [ "ensures" expr ] block ;
params       = [ param { "," param } [ "," ] ] ;
param        = IDENT ":" type ;
generics     = "<" IDENT { "," IDENT } ">" ;

struct_decl  = "struct" IDENT [ generics ] "{" [ fields ] "}" ;
fields       = field_decl { "," field_decl } [ "," ] ;
field_decl   = IDENT ":" type ;
enum_decl    = "enum" IDENT [ generics ] "{" [ variants ] "}" ;
variants     = variant_decl { "," variant_decl } [ "," ] ;
variant_decl = IDENT [ "(" [ type { "," type } [ "," ] ] ")" ] ;
type_decl    = "type" IDENT [ generics ] "=" type ";" ;
const_decl   = "const" IDENT ":" type "=" expr ";" ;

theorem_decl = "theorem" IDENT "(" [ params ] ")" ":" prop proof_block ;
prop         = prop_imp ;
prop_imp     = prop_or [ "->" prop_imp ] ;
prop_or      = prop_and { "||" prop_and } ;
prop_and     = prop_atom { "&&" prop_atom } ;
prop_atom    = "true" | "false" | IDENT | "(" prop ")" ;
proof_block  = "{" { proof_stmt } "}" ;
proof_stmt   = "assume" IDENT ":" prop ";"
             | "exact" IDENT ";"
             | "intro" IDENT ":" prop proof_block
             | "apply" IDENT "(" IDENT ")" ";"
             | "split" proof_block proof_block
             | "first" "(" IDENT ")" ";"
             | "second" "(" IDENT ")" ";"
             | "left" proof_block
             | "right" proof_block
             | "cases" IDENT "{" IDENT ":" prop "=>" proof_block ","
                              IDENT ":" prop "=>" proof_block "}"
             | "trivial" ";"
             | "absurd" "(" IDENT ")" ";" ;

block        = "{" { stmt } [ expr ] "}" ;
stmt         = let_stmt | assign_stmt | expr ";" ;
assign_stmt  = place "=" expr ";" ;
place        = IDENT { "." IDENT } ;
let_stmt     = "let" [ "mut" ] IDENT [ ":" type ] "=" expr ";" ;

expr         = if_expr | match_expr | while_expr | return_expr
             | break_expr | continue_expr | binary_expr ;
if_expr      = "if" condition block [ "else" ( if_expr | block ) ] ;
condition    = expr ;                   (* no bare struct literal here *)
match_expr   = "match" condition "{" [ match_arms ] "}" ;
match_arms   = match_arm { "," match_arm } [ "," ] ;
match_arm    = pattern "=>" expr ;
while_expr   = "while" condition block ;
return_expr  = "return" [ expr ] ;
break_expr   = "break" ;
continue_expr= "continue" ;

binary_expr  = unary_expr { binop unary_expr } ;
binop        = "||" | "&&" | "==" | "!=" | "<" | "<=" | ">" | ">="
             | "+" | "-" | "*" | "/" | "%" ;
unary_expr   = [ "-" | "!" | "&" [ "mut" ] ] deref_expr ;
deref_expr   = { "*" } postfix_expr ;
postfix_expr = primary_expr { call_suffix | field_suffix } ;
call_suffix  = "(" [ args ] ")" ;
args         = expr { "," expr } [ "," ] ;
field_suffix = "." IDENT ;

primary_expr = INT | STRING | "true" | "false" | path
             | "(" [ expr { "," expr } [ "," ] ] ")"
             | struct_expr | block ;
struct_expr  = path "{" [ field_inits ] "}" ;
field_inits  = field_init { "," field_init } [ "," ] ;
field_init   = IDENT ":" expr ;

type         = type_path | tuple_type | ref_type | fn_type ;
type_path    = IDENT [ "<" type { "," type } [ "," ] ">" ] ;
tuple_type   = "(" [ type { "," type } [ "," ] ] ")" ;
ref_type     = "&" [ "mut" ] type ;
fn_type      = "fn" "(" [ type { "," type } [ "," ] ] ")" [ "->" type ] ;

pattern      = "_" | IDENT | INT | "true" | "false"
             | path_pattern | tuple_pattern ;
path_pattern = path [ "(" [ pattern { "," pattern } [ "," ] ] ")" ] ;
tuple_pattern= "(" pattern { "," pattern } ")" ;
```

`Unit` is the primitive unit type; `()` is the unit value (and the empty tuple
type). `Never` is the type of diverging expressions (`return`, `break`,
`continue`).

## 4. Precedence and associativity

Lowest to highest; all binary operators are left-associative in v0.1:

| Level | Operators |
| --- | --- |
| 1 | `\|\|` |
| 2 | `&&` |
| 3 | `==` `!=` `<` `<=` `>` `>=` |
| 4 | `+` `-` |
| 5 | `*` `/` `%` |
| 6 | unary `-` `!` `&` `&mut` `*` (dereference) |
| 7 | postfix call, field access |

## 5. Modules and entry point

- Every `.q` file is a module. `mod geometry;` in `main.q` loads `geometry.q`
  from the same directory.
- Items are referred to with paths: `geometry::area(...)`.
- `use geometry::area;` imports a name into the current module.
- `quintry run main.q` starts at `main.q`, which must define `fn main()`.
  (`quintry` CLI details are documented when the driver exists.)

## 6. Console and file I/O (provisional)

Provided by the runtime as ordinary functions, not built into the grammar:

```q
std::io::print(text: Text)
std::io::println(text: Text)
std::io::read_line() -> Text
std::fs::read(path: Text) -> Text
std::fs::write(path: Text, contents: Text)
```

Names and signatures are provisional until the runtime exists.

## 7. Deferred

Block comments, char literals, floats, hex/binary/octal integers, raw and
multi-line strings, `\u{...}` escapes, arrays/slices, closures, traits,
`pub`, attributes, `loop`, `for`, `unsafe`, macros, and the final
theorem/proof surface syntax.

## 8. Generics

Added in M6.3/M6.4.

Syntax:

- Declarations: `fn identity<T>(...)`, `struct Pair<T, U> { ... }`,
  `enum Option<T> { ... }`, `type Pair<A, B> = ...`.
- Type application: `Option<Int>`, `Pair<Int, Bool>`, nested:
  `Option<Pair<Int, Bool>>`.
- Expression paths may carry turbofish arguments: `identity::<Bool>(true)`.
  Section 3's `path` is extended with an optional `::<...>` suffix.

Semantics:

- Type parameters are scoped to their declaration and are rigid inside
  function bodies: no operation may assume anything about them (for example,
  `x + 1` where `x: T` is an error).
- There are no trait bounds, const generics, or higher-kinded types.
- Generic arguments are validated for arity (`E0702`).
- Call and construction sites infer type arguments from argument and field
  types; a parameter that cannot be determined is an error (`E0705`).
  Explicit turbofish arguments take precedence.
- Generic arguments are not allowed in patterns or `use` declarations
  (`E0703`).
- Generic code is monomorphized before MIR lowering; there is no runtime
  generic dispatch.

## 9. Mutation

Added in M7.

- `let mut x = ...;` declares a mutable binding; `let x = ...;` is immutable.
- Assignment is a statement: `place = expr;` where
  `place = IDENT { "." IDENT }` (a local or a nested field of one).
- The right-hand side is evaluated exactly once and must be type-compatible
  with the place. Assignment has type `Unit` and produces no value.
- Field assignment requires the *root* binding to be mutable.
- Function parameters are immutable.
- Shadowing creates an independent binding with its own mutability.
- Invalid targets (`10 = x;`, `f() = x;`) are rejected.
- There is no compound assignment, no indexing, and no mutable references
  yet (those belong to the ownership/borrowing milestone).

```q
fn main() {
    let mut player = Player { health: 100, score: 0 };
    player.health = 75;
    player.score = 10;
}
```

## 10. Dereferencing and reborrowing

Added in M8.5.

- `*place` reads through a reference (`&T` or `&mut T`).
- `*place = value;` writes through a **mutable** reference (`&mut T` only).
  Writing through `&T` is an error (`E0917`).
- `&*r` and `&mut *r` are reborrows: a new loan derived from `r`'s loan.
  `&mut *r` requires `r: &mut T` (or a chain of mutable dereferences);
  a mutable reborrow from a shared reference is `E0910`.
- Dereference chains (`**r`) are allowed; field projections compose with
  dereferences (`(*r).field`, `r.field` is not auto-deref).
- While a child (reborrow) loan is live, access through the parent reference
  is restricted; once the child expires, the parent is usable again.
- Reads do not conflict with live loans in the current checker (documented
  limitation); borrow creation, writes and moves do.

## 11. Theorems and proofs

Added in M10.

- `theorem NAME(params): prop { proof }` declares a theorem.
- A parameter whose type is written `prop` declares an **atomic proposition**:
  `theorem t(A: prop, B: prop): A -> B -> A { ... }`. Atoms have stable
  structural identity (their names); other parameter types are rejected.
- Propositions: `true`, `false`, atoms, `&&`, `||`, `->` (right-associative),
  with the usual parentheses. These are QPT propositions, not host boolean
  expressions; host expressions such as `a + 0 == a` are not supported.
- Proof statements map one-to-one to QPT kernel rules:
  `assume`/`exact` (context and assumption reference), `intro`/`apply`
  (implication), `split`/`first`/`second` (conjunction), `left`/`right`/`cases`
  (disjunction), `trivial` (truth), `absurd` (falsehood).
- Assumption names resolve to the nearest enclosing binding and are translated
  to the kernel's de Bruijn indices.
- Elaboration is **not** verification: only the QPT kernel can mark a theorem
  `VERIFIED`. A theorem with no proof is `UNPROVEN` (`W0301`); a proof rejected
  by the kernel is `INVALID` (`E1006`).
