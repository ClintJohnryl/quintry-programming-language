fn positive(value: Int) -> Int
    requires value > 0
{
    value
}

fn main() -> Int {
    let x = 5;
    if x > 0 {
        let doubled = positive(x) * 2;
        println(doubled);
        doubled
    } else {
        0
    }
}
