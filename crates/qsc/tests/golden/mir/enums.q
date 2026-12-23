enum Color {
    Red,
    Rgb(Int, Int, Int),
}

const R: Color = Color::Red;

fn main() -> Color {
    Color::Rgb(1, 2, 3)
}
