fn identity<T>(value: T) -> T {
    value
}

fn divide(a: Int, b: Int) -> Int
    requires b != 0
    ensures result * b + a % b == a
{
    a / b
}

fn no_return_type(x: Int) {
    let y = x;
}
