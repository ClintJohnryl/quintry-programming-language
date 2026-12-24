enum OptionInt { Some(Int), None }

fn main() -> Int {
    let mut total = 0;
    for i in 0..3 {
        total += i;
    };
    let mut item = OptionInt::Some(2);
    while let OptionInt::Some(n) = item {
        total += n;
        item = OptionInt::None;
    };
    loop {
        break;
    };
    if let OptionInt::Some(n) = item {
        total += n;
    } else {
        total += 1;
    };
    total
}
