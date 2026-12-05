import Lean

namespace W163.Fourteen

structure Square where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def bit (b : Bool) : Nat := if b then 1 else 0
def occ (s : Square) : Nat := bit s.a + bit s.b + bit s.c + bit s.d
def ub (s : Square) : Nat := bit (s.a ^^ s.b) + bit (s.c ^^ s.d)
def vb (s : Square) : Nat := bit (s.a ^^ s.c) + bit (s.b ^^ s.d)
def ones (s : Square) : Nat := if occ s = 1 then 1 else 0
def threes (s : Square) : Nat := if occ s = 3 then 1 else 0
def full (s : Square) : Nat := if occ s = 4 then 1 else 0
def diag (s : Square) : Nat := if occ s = 2 ∧ ub s = 2 ∧ vb s = 2 then 1 else 0
def upair (s : Square) : Nat := if occ s = 2 ∧ ub s = 0 then 1 else 0
def vpair (s : Square) : Nat := if occ s = 2 ∧ vb s = 0 then 1 else 0

theorem local_counts (s : Square) :
    ub s = ones s + threes s + 2 * (vpair s + diag s) ∧
    vb s = ones s + threes s + 2 * (upair s + diag s) ∧
    occ s = ones s + 3 * threes s + 2 * (upair s + vpair s + diag s) + 4 * full s := by
  cases s with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

def total (f : Square → Nat) : List Square → Nat
  | [] => 0
  | s :: xs => f s + total f xs

theorem global_counts (xs : List Square) :
    total ub xs = total ones xs + total threes xs + 2 * (total vpair xs + total diag xs) ∧
    total vb xs = total ones xs + total threes xs + 2 * (total upair xs + total diag xs) ∧
    total occ xs = total ones xs + 3 * total threes xs +
      2 * (total upair xs + total vpair xs + total diag xs) + 4 * total full xs := by
  induction xs with
  | nil => simp [total]
  | cons s xs ih =>
    obtain ⟨hu,hv,ho⟩ := local_counts s
    obtain ⟨iu,iv,io⟩ := ih
    simp only [total]
    constructor
    · omega
    constructor <;> omega

theorem classify_counts (a b d p q f : Nat)
    (hu : a + b + 2 * (q + d) = 2)
    (hv : a + b + 2 * (p + d) = 2)
    (ho : (a + 3 * b + 2 * (p + q + d) + 4 * f) % 4 = 2) :
    p = 0 ∧ q = 0 ∧
    ((a = 2 ∧ b = 0 ∧ d = 0) ∨
     (a = 0 ∧ b = 2 ∧ d = 0) ∨
     (a = 0 ∧ b = 0 ∧ d = 1)) := by
  omega

theorem classify_orbits (xs : List Square)
    (hu : total ub xs = 2) (hv : total vb xs = 2)
    (ho : total occ xs % 4 = 2) :
    total upair xs = 0 ∧ total vpair xs = 0 ∧
    ((total ones xs = 2 ∧ total threes xs = 0 ∧ total diag xs = 0) ∨
     (total ones xs = 0 ∧ total threes xs = 2 ∧ total diag xs = 0) ∨
     (total ones xs = 0 ∧ total threes xs = 0 ∧ total diag xs = 1)) := by
  obtain ⟨h1,h2,h3⟩ := global_counts xs
  exact classify_counts (total ones xs) (total threes xs) (total diag xs)
    (total upair xs) (total vpair xs) (total full xs)
    (by omega) (by omega) (by omega)

theorem singleton_or_diagonal_agree (s : Square)
    :
    (ones s = 1 ∨ diag s = 1) →
    (s.a && !s.b) = (s.a && !s.c) ∧
    (s.b && !s.a) = (s.b && !s.d) ∧
    (s.c && !s.d) = (s.c && !s.a) ∧
    (s.d && !s.c) = (s.d && !s.b) := by
  cases s with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

-- Each full square contributes two u-edges (hence zero parity), whereas
-- a triple contributes one. This bit-level statement is used after
-- projecting matching representatives to a separating linear functional.
def uedges (s : Square) : Nat := bit (s.a && s.b) + bit (s.c && s.d)

theorem edge_parity (s : Square) :
    uedges s = threes s + upair s + 2 * full s := by
  cases s with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms local_counts
#print axioms global_counts
#print axioms classify_counts
#print axioms classify_orbits
#print axioms singleton_or_diagonal_agree
#print axioms edge_parity
end W163.Fourteen
