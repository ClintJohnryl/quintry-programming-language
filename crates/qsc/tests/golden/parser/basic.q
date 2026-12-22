// A small but complete program.
mod geometry;
use geometry::area;

fn main() {
    let width = 3;
    let height = 4;
    let total = area(width, height);
    if total > 10 {
        print(total);
    } else {
        print(0);
    }
}
