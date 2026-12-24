struct Point {
    x: Int,
    y: Int,
}

enum Shape {
    Circle(Int),
    Square(Int),
}

fn area(shape: Shape) -> Int {
    match shape {
        Shape::Circle(radius) => radius * radius,
        Shape::Square(side) => side * side,
    }
}

fn main() -> Int {
    let origin = Point { x: 0, y: 0 };
    let total = area(Shape::Circle(2)) + area(Shape::Square(3)) + origin.x;
    println(total);
    total
}
