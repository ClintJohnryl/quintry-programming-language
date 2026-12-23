struct Point {
    x: Int,
    y: Int,
}

enum Color {
    Red,
    Rgb(Int, Int, Int),
}

type Number = Int;

const ORIGIN: Point = Point { x: 0, y: 0 };

fn main(p: Point) -> Int {
    let c = Color::Rgb(1, 2, 3);
    let r = Color::Red;
    let n: Number = p.x + p.y;
    n
}
