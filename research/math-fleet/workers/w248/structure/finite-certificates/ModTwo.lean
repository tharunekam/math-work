import DistanceCertificate

namespace MO515077.ModTwo

open DistanceCertificate

/-- The labels correspond respectively to 1, S, T, ST, TS and STS. -/
inductive Vertex where
  | one | s | t | st | ts | sts
  deriving DecidableEq, Repr

open Vertex

def all : List Vertex := [.one, .s, .t, .st, .ts, .sts]

def code : Vertex → Nat
  | .one => 9 | .s => 6 | .t => 13 | .st => 7 | .ts => 14 | .sts => 11

/-- Bits, from most to least significant, are the matrix entries a,b,c,d. -/
def determinant (x : Nat) : Nat :=
  ((x/8%2)*(x%2) + (x/4%2)*(x/2%2)) % 2

def leftS : Vertex → Vertex
  | .one => .s | .s => .one | .t => .st | .st => .t | .ts => .sts | .sts => .ts

def leftT : Vertex → Vertex
  | .one => .t | .s => .ts | .t => .one | .st => .sts | .ts => .s | .sts => .st

def label : Vertex → Nat
  | .one => 0 | .s | .t => 1 | .st | .ts => 2 | .sts => 3

def adj (x y : Vertex) : Prop := leftS x = y ∨ leftT x = y

theorem complete (x : Fin 16) : determinant x = 1 ↔ x.val ∈ all.map code := by
  exact (by decide : ∀ k : Fin 16, determinant k = 1 ↔ k.val ∈ all.map code) x

theorem distinct : (all.map code).Nodup := by decide

theorem matrix_edges (v : Vertex) :
    let x := code v
    let a := x/8%2
    let b := x/4%2
    let c := x/2%2
    let d := x%2
    code (leftS v) = 8*c+4*d+2*a+b ∧
    code (leftT v) = 8*((a+c)%2)+4*((b+d)%2)+2*c+d := by
  cases v <;> decide

theorem certificate : Certificate one adj label where
  start := rfl
  zero := by intro x hx; cases x <;> simp_all [label]
  bound := by
    intro x y h
    rcases h with rfl | rfl <;> cases x <;> decide
  previous := by
    intro y d h
    cases y with
    | one => simp [label] at h
    | s => exact ⟨one, by simpa [label] using (Nat.succ.inj h), Or.inl rfl⟩
    | t => exact ⟨one, by simpa [label] using (Nat.succ.inj h), Or.inr rfl⟩
    | st => exact ⟨t, by simpa [label] using (Nat.succ.inj h), Or.inl rfl⟩
    | ts => exact ⟨s, by simpa [label] using (Nat.succ.inj h), Or.inr rfl⟩
    | sts => exact ⟨st, by simpa [label] using (Nat.succ.inj h), Or.inr rfl⟩

theorem distance (v : Vertex) (d : Nat) :
    (Path one adj v d ∧ ∀ e < d, ¬ Path one adj v e) ↔ label v = d :=
  exact_distance certificate v d

def count (d : Nat) : Nat := (all.filter (fun v => label v == d)).length

theorem counts : [count 0,count 1,count 2,count 3] = [1,2,2,1] := by decide

theorem extinct {d : Nat} (h : 4 ≤ d) : count d = 0 := by
  have a : (0 : Nat) ≠ d := by omega
  have b : (1 : Nat) ≠ d := by omega
  have c : (2 : Nat) ≠ d := by omega
  have e : (3 : Nat) ≠ d := by omega
  simp [count, all, label, a, b, c, e]

theorem peak : (∀ d < 1, count d ≤ count (d+1)) ∧ (∀ d ≥ 1, count (d+1) ≤ count d) := by
  constructor
  · intro d h
    have : d = 0 := by omega
    subst d
    decide
  · intro d h
    match d with
    | 0 => omega
    | 1 | 2 | 3 => decide
    | k+4 =>
      rw [extinct (by omega : 4 ≤ k+4+1), extinct (by omega : 4 ≤ k+4)]
      exact Nat.le_refl 0

#print axioms complete
#print axioms matrix_edges
#print axioms distance
#print axioms counts
#print axioms peak

end MO515077.ModTwo
