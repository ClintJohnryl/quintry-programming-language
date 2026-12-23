fn main() -> Int {
    let x = 1;
    let r = &x;
    match x {
        0 => 1,
        _ => 2,
    }
}
