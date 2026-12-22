fn main() {
    let x = {
        let y = 1;
        y + 1
    };
    while x > 0 {
        x - 1;
    }
    match x {
        0 => 1,
        Some(v) => v,
        (a, b) => a + b,
        _ => 3,
    }
}
