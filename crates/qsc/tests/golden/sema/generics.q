struct Pair<T, U> {
    first: T,
    second: U,
}

enum Option<T> {
    Some(T),
    None,
}

fn identity<T>(value: T) -> T {
    value
}

fn unwrap_or(value: Option<Int>, fallback: Int) -> Int {
    match value {
        Option::Some(inner) => inner,
        Option::None => fallback,
    }
}

fn main() -> Int {
    let pair = Pair { first: 1, second: true };
    let value = identity(pair.first);
    unwrap_or(Option::Some(value), 0)
}
