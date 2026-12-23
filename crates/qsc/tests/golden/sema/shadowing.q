fn main() -> Int {
    let x = 1;
    {
        let x = true;
        let y = x;
    };
    let x = 2;
    x
}
