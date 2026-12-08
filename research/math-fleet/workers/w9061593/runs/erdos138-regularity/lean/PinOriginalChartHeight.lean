import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- A common height can be fixed in the original domain while preserving a
second-moment lower bound for the total size of the retained height fibers. -/
theorem pin_original_chart_height {X Z : Type*} [Fintype Z] [Nonempty Z]
    (B : Finset X) (U : X → Finset Z) {β : ℝ} (bp : 0≤β)
    (mass : β*B.card ≤ ∑ h ∈ B, ((U h).card:ℝ)) :
    ∃ y : Z, β^2*B.card ≤ Fintype.card Z * ∑ h ∈ B.filter (fun h => y ∈ U h), ((U h).card:ℝ) := by
  classical
  let f (h : X) : ℝ := (U h).card
  let C (y : Z) : ℝ := ∑ h ∈ B, if y ∈ U h then f h else 0
  have row (h : X) : (∑ y : Z, if y ∈ U h then f h else 0)=f h^2 := by
    rw [←sum_filter]
    simp [f,pow_two]
  have fibers : (∑ y : Z, C y)=∑ h ∈ B, f h^2 := by
    simp only [C]
    rw [sum_comm]
    simp_rw [row]
  obtain ⟨y,_,hi⟩ := exists_max_image univ C univ_nonempty
  refine ⟨y,?_⟩
  have atMost : (∑ h ∈ B, f h^2) ≤ Fintype.card Z*C y := by
    rw [←fibers]
    simpa using (sum_le_sum (s:=univ) (fun t ht => hi t ht))
  have output : C y=∑ h ∈ B.filter (fun h => y ∈ U h), ((U h).card:ℝ) := by
    unfold C
    rw [←sum_filter]
  rw [←output]
  by_cases empty : B=∅
  · simp [empty,C]
  have size : 0<(B.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have cs : (∑ h ∈ B, f h)^2 ≤ (B.card:ℝ)*∑ h ∈ B, f h^2 := sq_sum_le_card_mul_sum_sq
  have inequality := (pow_le_pow_left₀ (mul_nonneg bp size.le) mass 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left atMost size.le))
  apply (mul_le_mul_iff_right₀ size).mp
  calc
    β^2*B.card*B.card = (β*B.card)^2 := by ring
    _ ≤ _ := inequality.trans_eq (by ring)

end E138Regularity.PhysicalProbeSampling
