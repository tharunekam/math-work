import Lean

namespace W163.SmallFeasibility

structure Square where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def bit (b : Bool) : Nat := if b then 1 else 0

def occupancy (s : Square) : Nat :=
  bit s.a + bit s.b + bit s.c + bit s.d

def ub (s : Square) : Nat := bit (s.a ^^ s.b) + bit (s.c ^^ s.d)
def vb (s : Square) : Nat := bit (s.a ^^ s.c) + bit (s.b ^^ s.d)
def ones (s : Square) : Nat := if occupancy s = 1 then 1 else 0
def threes (s : Square) : Nat := if occupancy s = 3 then 1 else 0
def full (s : Square) : Nat := if occupancy s = 4 then 1 else 0

/-- Every two-direction orbit with both boundary counts at most one
    is empty, full, a singleton, or a triple. -/
theorem local_accounting (s : Square) :
    ub s ≤ 1 → vb s ≤ 1 →
    ub s = ones s + threes s ∧
    vb s = ones s + threes s ∧
    occupancy s = 4 * full s + ones s + 3 * threes s := by
  cases s with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

def total (f : Square → Nat) : List Square → Nat
  | [] => 0
  | s :: xs => f s + total f xs

/-- Add the exact local counts over a partition into two-direction orbits. -/
theorem global_accounting (xs : List Square) :
    total ub xs ≤ 1 → total vb xs ≤ 1 →
    total ub xs = total ones xs + total threes xs ∧
    total vb xs = total ones xs + total threes xs ∧
    total occupancy xs =
      4 * total full xs + total ones xs + 3 * total threes xs := by
  induction xs with
  | nil => simp [total]
  | cons s xs ih =>
    intro hu hv
    simp only [total] at hu hv ⊢
    have hs := local_accounting s (by omega) (by omega)
    have ht := ih (by omega) (by omega)
    obtain ⟨hsu, hsv, hso⟩ := hs
    obtain ⟨htu, htv, hto⟩ := ht
    constructor
    · omega
    constructor <;> omega

/-- A 1 mod 4 set with exactly one unmatched point in each direction
    has one singleton orbit and no triple orbit. -/
theorem unique_singleton_count (xs : List Square)
    (hu : total ub xs = 1) (hv : total vb xs = 1)
    (ho : total occupancy xs % 4 = 1) :
    total ones xs = 1 ∧ total threes xs = 0 := by
  have h := global_accounting xs (by omega) (by omega)
  obtain ⟨h1, h2, h3⟩ := h
  constructor <;> omega

/-- The 3 mod 4 variant instead has one triple orbit. -/
theorem unique_triple_count (xs : List Square)
    (hu : total ub xs = 1) (hv : total vb xs = 1)
    (ho : total occupancy xs % 4 = 3) :
    total ones xs = 0 ∧ total threes xs = 1 := by
  have h := global_accounting xs (by omega) (by omega)
  obtain ⟨h1, h2, h3⟩ := h
  constructor <;> omega

/-- On a singleton orbit the unmatched occupied point for either
    direction is the same point. -/
theorem singleton_boundaries_agree (s : Square) :
    occupancy s = 1 →
    (s.a && !s.b) = (s.a && !s.c) ∧
    (s.b && !s.a) = (s.b && !s.d) ∧
    (s.c && !s.d) = (s.c && !s.a) ∧
    (s.d && !s.c) = (s.d && !s.b) := by
  cases s with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms local_accounting
#print axioms global_accounting
#print axioms unique_singleton_count
#print axioms unique_triple_count
#print axioms singleton_boundaries_agree

end W163.SmallFeasibility
