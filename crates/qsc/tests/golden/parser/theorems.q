theorem identity(A: prop): A -> A {
    intro a: A {
        exact a;
    }
}

theorem and_comm(A: prop, B: prop): (A && B) -> (B && A) {
    intro h: A && B {
        split {
            second(h);
        } {
            first(h);
        }
    }
}
