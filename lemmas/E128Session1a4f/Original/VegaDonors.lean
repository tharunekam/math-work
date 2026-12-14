import E128Session1a4f.Original.W160Mask
import E128Session1a4f.Original.Interpolation

/- Exact original declaration blocks, extracted by sess-20261214-0603-1a4f.
Source: cab699ae1168696a0bef6ff3be234429737df6b2; W9061604/W160/W17.
Use this closure or the original full closure consistently, never both. -/
namespace W9061604VegaDonors

open W160VegaRounding
open scoped BigOperators

abbrev X := Fin 14

private def label : V → Nat
  | .inl i => i.val
  | .inr i => 8 + i.val

private def fromLabel (n : Nat) : V :=
  if h : n < 8 then .inl ⟨n, h⟩
  else .inr ⟨(n - 8) % 8, Nat.mod_lt _ (by decide)⟩

/-- The last label denotes 13 in the first donor and 14 in the second. -/
def vertex (second : Bool) (i : X) : V :=
  fromLabel (if second && decide (i.val = 13) then 14 else i.val)

def donorRel (second : Bool) (i j : X) : Prop := adj (vertex second i) (vertex second j)

instance (second : Bool) : DecidableRel (donorRel second) :=
  fun i j => inferInstanceAs (Decidable (adj (vertex second i) (vertex second j)))


private def heavyMasks : Array Nat := #[255, 4624, 255, 766]

private def occupiedMasks : Array Nat := #[16383, 16342, 16383, 16382]

def selected (d : Fin 4) (j : X) : Bool :=
  (heavyMasks[d.val]!).testBit j.val

def occupied (d : Fin 4) (j : X) : Bool :=
  (occupiedMasks[d.val]!).testBit j.val


def Heavy (d : Fin 4) (w : X → ℝ) : Prop :=
  1/2 < ∑ j, if selected d j then w j else 0

def ImageRegion (d : Fin 4) (w : X → ℝ) : Prop :=
  Heavy d w ∧ ∀ j, occupied d j = false → w j = 0

def SparseOn (second : Bool) (domain : (X → ℝ) → Prop) : Prop :=
  ∀ w : X → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬(donorRel second) i j) →
      (∑ i, if a i then w i else 0) ≤ 2/5) → domain w →
    ∃ t : X → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ (∑ i, t i) = 1/2 ∧
      W160Interpolation.edge (donorRel second) t t ≤ 1/25


end W9061604VegaDonors
