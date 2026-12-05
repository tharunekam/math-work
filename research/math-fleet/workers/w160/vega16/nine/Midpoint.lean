import Mathlib

/-! Coverage of a simplex after replacing either endpoint of one edge by its midpoint. -/
namespace W160Subdivision
open scoped BigOperators
variable {I X : Type*} [Fintype I] [DecidableEq I]

def Covers (v : I → X → ℝ) (w : X → ℝ) : Prop :=
  ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ ∀ x, (∑ i, a i * v i x) = w x

noncomputable def replaceEndpoint (v : I → X → ℝ) (p q i : I) (x : X) : ℝ :=
  if i = p then (v p x + v q x) / 2 else v i x

noncomputable def splitCoeff (a : I → ℝ) (p q i : I) : ℝ :=
  a i + (if i = p then a p else 0) - (if i = q then a p else 0)

theorem left_cover (v : I → X → ℝ) (w : X → ℝ) (p q : I) (hpq : p ≠ q)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (h1 : (∑ i, a i) = 1)
    (hw : ∀ x, (∑ i, a i * v i x) = w x) (hle : a p ≤ a q) :
    Covers (replaceEndpoint v p q) w := by
  refine ⟨splitCoeff a p q, ?_, ?_, ?_⟩
  · intro i
    by_cases hip : i = p
    · subst i
      simpa [splitCoeff, hpq] using add_nonneg (ha p) (ha p)
    · by_cases hiq : i = q
      · subst i
        simpa [splitCoeff, hpq.symm] using sub_nonneg.mpr hle
      · simpa [splitCoeff, hip, hiq] using ha i
  · simpa [splitCoeff, Finset.sum_add_distrib, Finset.sum_sub_distrib] using h1
  · intro x
    have term (i : I) : splitCoeff a p q i * replaceEndpoint v p q i x =
        a i * v i x + (if i = p then a p * v q x else 0) -
          (if i = q then a p * v q x else 0) := by
      by_cases hip : i = p
      · subst i
        simp [splitCoeff, replaceEndpoint, hpq]
        ring
      · by_cases hiq : i = q
        · subst i
          simp [splitCoeff, replaceEndpoint, hpq.symm]
          ring
        · simp [splitCoeff, replaceEndpoint, hip, hiq]
    simp_rw [term]
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib] using hw x

theorem midpoint_covers (v : I → X → ℝ) (w : X → ℝ) (p q : I) (hpq : p ≠ q)
    (hw : Covers v w) :
    Covers (replaceEndpoint v p q) w ∨ Covers (replaceEndpoint v q p) w := by
  obtain ⟨a,ha,h1,hw⟩ := hw
  rcases le_total (a p) (a q) with h | h
  · exact Or.inl (left_cover v w p q hpq a ha h1 hw h)
  · exact Or.inr (left_cover v w q p hpq.symm a ha h1 hw h)

end W160Subdivision
