fn main() -> Int {
    let mut total = 0;
    for i in 0..=10 {
        if i % 2 == 0 {
            total += i;
        };
    };
    let mut n = 3;
    while n > 0 {
        total += n;
        n -= 1;
    };
    println(total);
    total
}
