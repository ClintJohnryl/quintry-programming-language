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

fn classify(n: Int) -> Int {
    match n {
        0 => 10,
        _ => 20,
    }
}

fn main() -> Int {
    unwrap_or(Option::Some(3), 0) + classify(1)
}
