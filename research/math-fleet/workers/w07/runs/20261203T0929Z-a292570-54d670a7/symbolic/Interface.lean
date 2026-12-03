import OMAReductions.R_oeis_a292570_R1

namespace A292570

structure Masks where
  start : ℕ → ℕ
  edge : ℕ → ℕ → ℕ
  finish : ℕ → ℕ

def walk (m : Masks) : ℕ → ℕ → List ℕ → ℕ
  | s, a, [] => s &&& m.finish a
  | s, a, b :: l => walk m (s &&& m.edge a b) b l

def accepts (m : Masks) : List ℕ → ℕ
  | [] => 0
  | a :: l => walk m (m.start a) a l

def Covers (m : Masks) : Prop :=
  ∀ l : List ℕ, l.Perm (List.range 10) → l.getLast? ≠ some 0 → accepts m l ≠ 0

end A292570
