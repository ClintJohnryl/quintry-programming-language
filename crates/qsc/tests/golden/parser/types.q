struct Point {
    x: Int,
    y: Int,
}

enum Option<T> {
    Some(T),
    None,
}

type Pair<A, B> = (A, B);

const ORIGIN: Point = Point { x: 0, y: 0 };

fn apply(f: fn(Int) -> Bool, value: &mut Int) -> Option<(Int, Bool)> {
    if f(0) {
        Some((1, true))
    } else {
        None
    }
}
