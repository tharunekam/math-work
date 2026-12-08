import Mathlib

/-! Local phase inequalities and exact consistency of terminal prescriptions for
a replacement of one cube direction. See one_row_coverage_cost.md. -/

namespace MathFleet.W58.OneRowClosure

/-- The even and odd inputs are the actual retained flags of the marked row.
The other two arguments are its unmarked rungs. -/
def valid (e o r t : Bool) : Prop :=
  (e = true ∨ o = true ∨ r = true ∨ t = true) ∧
  (e = false ∨ o = false ∨ r = false ∨ t = false)

theorem rung_phases (e o r t : Bool) :
    valid e o r t ↔
      ((r = true ∧ t = true) → e = true → (!o) = true) ∧
      ((r = false ∧ t = false) → (!o) = true → e = true) := by
  unfold valid
  cases e <;> cases o <;> cases r <;> cases t <;> decide

variable {V : Type*}

/-- The set of phase-one sites is closed under the directed rung constraints. -/
def Closed (arc : V → V → Prop) (u : V → Prop) : Prop :=
  ∀ a b, arc a b → u a → u b

theorem propagates {arc : V → V → Prop} {u : V → Prop} (h : Closed arc u)
    {x y : V} (p : Relation.ReflTransGen arc x y) (hx : u x) : u y := by
  induction p with
  | refl => exact hx
  | tail _ step ih => exact h _ _ step ih

/-- A prescribed phase-one and phase-zero set extend to a feasible row
precisely when no directed path connects the two prescriptions. -/
theorem terminal_extension (arc : V → V → Prop) (one zero : V → Prop) :
    (∃ u : V → Prop, Closed arc u ∧ (∀ x, one x → u x) ∧
        (∀ x, zero x → ¬ u x)) ↔
      ∀ x y, one x → zero y → ¬ Relation.ReflTransGen arc x y := by
  constructor
  · rintro ⟨u, hu, h1, h0⟩ x y hx hy p
    exact h0 y hy (propagates hu p (h1 x hx))
  · intro h
    refine ⟨fun y => ∃ x, one x ∧ Relation.ReflTransGen arc x y, ?_, ?_, ?_⟩
    · intro a b step ha
      obtain ⟨x, hx, path⟩ := ha
      exact ⟨x, hx, path.tail step⟩
    · intro x hx
      exact ⟨x, hx, Relation.ReflTransGen.refl⟩
    · rintro y hy ⟨x, hx, path⟩
      exact h x y hx hy path

#print axioms rung_phases
#print axioms terminal_extension

end MathFleet.W58.OneRowClosure
