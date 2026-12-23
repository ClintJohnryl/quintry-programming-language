struct Point {
    x: Int,
    y: Int,
}

fn main() -> Int {
    let mut p = Point { x: 1, y: 2 };
    p.x = 10;
    p.y = p.x + 5;

    let mut total = 0;
    let mut i = 0;
    while i < 3 {
        total = total + i;
        i = i + 1;
    };
    total + p.y
}
