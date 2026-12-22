// Basic token coverage.
fn add(a: Int, b: Int) -> Int {
    let sum = a + b;
    if sum > 0 {
        sum
    } else {
        0
    }
}

fn main() {
    let x = add(1, 2);
    print(x);
}
