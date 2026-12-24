fn greet(name: Text) -> Text {
    "hello, " + name
}

fn main() -> Bool {
    let greeting = greet("world");
    print(greeting);
    greeting == "hello, world"
}
