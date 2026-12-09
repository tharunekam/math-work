import Init

private inductive BadRow where
  | packet (a b c d : Fin 16) (omit : Fin 4) (s : Bool)

structure ExampleMachine where
  clauses : Nat
  watches : Nat
  value : Nat
  level : Nat
  why : Nat

private def startBad (n : Nat) : ExampleMachine := Id.run do
  let mut s : ExampleMachine := {clauses := n, watches := n,
    value := n, level := n,
    why := n}
  s := {s with value := n + 1}
  return s
