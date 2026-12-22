theorem add_zero(a: Int): a + 0 == a {
    reflexivity;
}

theorem add_comm(a: Int, b: Int): a + b == b + a {
    induction a;
    simp;
}
