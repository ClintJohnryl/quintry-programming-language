struct Point {
    x: Int,
    y: Int,
}

fn main() -> Int {
    let p = Point { x: 1, y: 2 };
    p.x + p.y
}
