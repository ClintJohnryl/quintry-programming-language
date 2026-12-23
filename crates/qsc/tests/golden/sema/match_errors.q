enum Color {
    Red,
    Green,
}

fn missing(color: Color) -> Int {
    match color {
        Color::Red => 1,
    }
}

fn unreachable(x: Int) -> Int {
    match x {
        _ => 0,
        1 => 2,
    }
}
