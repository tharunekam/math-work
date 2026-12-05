import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! A sharp example for the punctured-grid theorem with all projective directions. -/

namespace W38.GridSharpness

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Coefficient vectors on the two affine lines with first or second coordinate one. -/
def forms : Finset (F × F) :=
  (({1} : Finset F) ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ ({1} : Finset F))

@[simp] theorem mem_forms (x y : F) : (x,y) ∈ forms F ↔ x = 1 ∨ y = 1 := by
  simp [forms, eq_comm]

theorem card_forms : (forms F).card = 2 * (Fintype.card F - 1) + 1 := by
  let A := ({1} : Finset F) ×ˢ (Finset.univ : Finset F)
  let B := (Finset.univ : Finset F) ×ˢ ({1} : Finset F)
  have hinter : A ∩ B = {(1,1)} := by
    ext p
    rcases p with ⟨x,y⟩
    simp [A, B, Prod.ext_iff, eq_comm]
  have hcard := Finset.card_union_add_card_inter A B
  change (A ∪ B).card = _
  rw [hinter, Finset.card_singleton] at hcard
  have hA : A.card = Fintype.card F := by simp [A]
  have hB : B.card = Fintype.card F := by simp [B]
  rw [hA, hB] at hcard
  have hp : 0 < Fintype.card F := Fintype.card_pos
  omega

/-- Every nonzero grid point takes every scalar value on these coefficient vectors. -/
theorem represents_every_scalar (x y c : F) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ p ∈ forms F, p.1*x + p.2*y = c := by
  rcases hne with hx | hy
  · refine ⟨((c-y)/x,1), (mem_forms F _ _).mpr (Or.inr rfl), ?_⟩
    change ((c-y)/x)*x + 1*y = c
    rw [div_mul_cancel₀ _ hx, one_mul, sub_add_cancel]
  · refine ⟨(1,(c-x)/y), (mem_forms F _ _).mpr (Or.inl rfl), ?_⟩
    change 1*x + ((c-x)/y)*y = c
    rw [one_mul, div_mul_cancel₀ _ hy]
    ring

/-- The two possible scalar parameters on a ray are the two reciprocal coordinates,
with zero coordinates omitted. This gives exactly three singleton directions. -/
theorem ray_parameters (x y : F) :
    (Finset.univ.filter (fun t : F => (t*x,t*y) ∈ forms F)) =
      (if x = 0 then ∅ else {x⁻¹} : Finset F) ∪ (if y = 0 then ∅ else {y⁻¹}) := by
  ext t
  have hcoord (z : F) : t*z = 1 ↔ t ∈ (if z = 0 then ∅ else {z⁻¹} : Finset F) := by
    by_cases hz : z = 0
    · simp [hz]
    · simp only [if_neg hz, Finset.mem_singleton]
      constructor
      · intro h
        calc
          t = (t*z)*z⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz, mul_one]
          _ = z⁻¹ := by rw [h, one_mul]
      · rintro rfl
        exact inv_mul_cancel₀ hz
  rw [Finset.mem_filter, Finset.mem_union, mem_forms]
  simpa only [Finset.mem_univ, true_and] using or_congr (hcoord x) (hcoord y)

end W38.GridSharpness
