struct Counter {
    value: Int,
}

fn bump(counter: &mut Counter) {
    (*counter).value += 1;
}

fn main() -> Int {
    let mut counter = Counter { value: 0 };
    let shared = &counter.value;
    println(*shared);
    bump(&mut counter);
    bump(&mut counter);
    println(counter.value);
    counter.value
}
