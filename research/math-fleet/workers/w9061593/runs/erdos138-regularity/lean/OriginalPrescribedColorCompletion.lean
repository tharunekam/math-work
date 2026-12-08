import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open Finset

namespace E138Regularity.GowersIndicatorTransfer

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem outside_disjoint {I R B : Finset X} (inside : R ⊆ I) (outside : B ⊆ Iᶜ) :
    Disjoint R B := by
  exact Finset.disjoint_left.mpr fun _ hR hB => (Finset.mem_compl.mp (outside hB)) (inside hR)

/-- Prescribe the entire input coloring and the total number of exterior red sites simultaneously. -/
theorem prescribed_colors_and_total (I R : Finset X) (inside : R ⊆ I) {T : ℕ}
    (possible : T ≤ Iᶜ.card) :
    ∃ A : Finset X, A ∩ I = R ∧ A.card = R.card + T := by
  obtain ⟨B, outside, size⟩ := Finset.exists_subset_card_eq possible
  refine ⟨R ∪ B, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨red, phys⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp red with fromR | fromB
      · exact fromR
      · exact False.elim ((Finset.mem_compl.mp (outside fromB)) phys)
    · intro hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, inside hx⟩
  · rw [Finset.card_union_of_disjoint (outside_disjoint inside outside), size]

/-- The true global empirical density drift is exactly the chosen exterior count rounding error
divided by the whole group size. This includes both extreme colorings. -/
theorem completion_density_drift {I R B : Finset X} (inside : R ⊆ I) (outside : B ⊆ Iᶜ)
    {δ : ℝ} (density : (R.card : ℝ) = δ * I.card) (positive : 0 < (Fintype.card X : ℝ)) :
    ((R ∪ B).card : ℝ) / Fintype.card X - δ =
      ((B.card : ℝ) - δ * Iᶜ.card) / Fintype.card X := by
  have total : ((Iᶜ).card : ℝ) + I.card = Fintype.card X := by
    exact_mod_cast Finset.card_compl_add_card I
  apply (eq_div_iff positive.ne').2
  rw [sub_mul, div_mul_cancel₀ _ positive.ne', Finset.card_union_of_disjoint (outside_disjoint inside outside),
    Nat.cast_add, density, ← total]
  ring

noncomputable def siteBit (A : Finset X) (x : X) : ℝ := if x ∈ A then 1 else 0

/-- Pointwise decomposition of the actual globally balanced indicator into the original
balanced coloring, the centered exterior noise, and the two deterministic rounding drifts. -/
theorem prescribed_color_error_at {I R B : Finset X} (inside : R ⊆ I) (outside : B ⊆ Iᶜ)
    (δ a empirical : ℝ) (x : X) :
    (siteBit (R ∪ B) x - empirical) - (siteBit R x - δ * siteBit I x) =
      (siteBit B x - a * (1 - siteBit I x)) +
        ((a - δ) * (1 - siteBit I x) - (empirical - δ)) := by
  have disjoint := outside_disjoint inside outside
  have add : siteBit (R ∪ B) x = siteBit R x + siteBit B x := by
    by_cases hr : x ∈ R
    · have hb := (Finset.disjoint_left.mp disjoint) hr
      simp [siteBit, hr, hb]
    · simp [siteBit, hr]
  rw [add]
  ring

end E138Regularity.GowersIndicatorTransfer
