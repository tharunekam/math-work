import Mathlib

/- Original donor semantics: W9061604, W160, W17, @AmfixXx, @sanchan.
Dependency-closure review only; not yet compiled as a standalone package. -/

namespace W160Interpolation
open scoped BigOperators
variable {X I P : Type*} [Fintype X] [Fintype I] [Fintype P]

noncomputable def edge (R : X → X → Prop) [DecidableRel R] (f g : X → ℝ) : ℝ :=
  ∑ x, ∑ y, if R x y then f x * g y else 0

end W160Interpolation

namespace W160VegaRounding

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance


end W160VegaRounding

namespace W9061604VegaDonors
open W160VegaRounding
open scoped BigOperators

abbrev X := Fin 14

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

-- In the second donor, Fin 14 label 13 is original Vega16 label 14.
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
