fn both_true(a: Bool, b: Bool) -> Bool
    requires a && b
    ensures a
{
    a && b
}

fn divide(a: Int, b: Int) -> Int
    requires b != 0
    ensures result * b + a % b == a
{
    a / b
}

fn main() {
    println(both_true(true, true));
    println(divide(10, 2));
}
