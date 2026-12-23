struct Point {
    x: Int,
    y: Int,
}

fn main() -> Int {
    let mut point = Point { x: 1, y: 2 };
    let x_ref = &point.x;
    let y_ref = &mut point.y;
    x_ref;
    y_ref;
    point.x
}
