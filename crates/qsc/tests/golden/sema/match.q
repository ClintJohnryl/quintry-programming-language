enum Option {
    Some(Int),
    None,
}

fn unwrap_or(value: Option, fallback: Int) -> Int {
    match value {
        Option::Some(inner) => inner,
        Option::None => fallback,
    }
}

fn main() -> Int {
    unwrap_or(Option::Some(3), 0)
}
