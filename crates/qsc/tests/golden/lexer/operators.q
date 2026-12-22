fn ops() {
    let a = 1 + 2 - 3 * 4 / 5 % 6;
    let b = a == 1 != false;
    let c = a < 1 <= 2 > 3 >= 4;
    let d = true && false || !true;
    let e = &a;
    let f = & &a;
    let g = a::b::c;
}
