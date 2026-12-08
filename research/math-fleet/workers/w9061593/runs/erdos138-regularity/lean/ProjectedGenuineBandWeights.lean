import ObservedOriginalBohrGenerators

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- The full and graph-restricted marginals sum genuine observed vector
weights at exactly the same physical point. -/
noncomputable def physicalMarkMarginal {G V : Type*} [Fintype V]
    (w : G × V → ℝ) (z : G) : ℝ := ∑ v, w (z,v)

noncomputable def restrictedMarkMarginal {G V : Type*} [Fintype V]
    (w : G × V → ℝ) (S : Finset (G × V)) (z : G) : ℝ := by
  classical
  exact ∑ v, if (z,v) ∈ S then w (z,v) else 0

theorem restricted_mark_marginal_range {G V : Type*} [Fintype V]
    (w : G × V → ℝ) (S : Finset (G × V)) (wp : ∀ x, 0 ≤ w x) (z : G) :
    0 ≤ restrictedMarkMarginal w S z ∧ restrictedMarkMarginal w S z ≤ physicalMarkMarginal w z := by
  classical
  constructor
  · exact sum_nonneg (fun v _ => by split_ifs <;> first | exact wp _ | exact le_rfl)
  · apply sum_le_sum
    intro v _
    by_cases mem : (z,v) ∈ S <;> simp [mem,wp]

theorem restricted_mark_marginal_support {G V : Type*} [Fintype V] [DecidableEq G]
    (w : G × V → ℝ) (S : Finset (G × V)) {z : G} (outside : z ∉ S.image Prod.fst) :
    restrictedMarkMarginal w S z=0 := by
  classical
  apply sum_eq_zero
  intro v _
  exact if_neg (fun hx => outside (mem_image_of_mem Prod.fst hx))

theorem actual_projected_missing_mass {G V : Type*} [Fintype G] [Fintype V]
    (w : G × V → ℝ) (S : Finset (G × V)) :
    (∑ z, physicalMarkMarginal w z-restrictedMarkMarginal w S z)=
      ∑ x : G × V, if x ∈ S then 0 else w x := by
  classical
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  unfold physicalMarkMarginal restrictedMarkMarginal
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases mem : (z,v) ∈ S <;> simp [mem]

theorem actual_projected_fourier_loss {G V : Type*} [Fintype G] [Fintype V] [AddCommGroup G]
    (w : G × V → ℝ) (S : Finset (G × V)) (wp : ∀ x, 0 ≤ w x) (χ : AddChar G ℂ) :
    ‖OMA.AP4Counting.fourierCoeff (fun z => (restrictedMarkMarginal w S z:ℂ)) χ-
      OMA.AP4Counting.fourierCoeff (fun z => (physicalMarkMarginal w z:ℂ)) χ‖ ≤
        (∑ x : G × V, if x ∈ S then 0 else w x)/(Fintype.card G:ℝ) := by
  classical
  apply (observed_fourier_loss (physicalMarkMarginal w) (restrictedMarkMarginal w S)
    (fun z => (restricted_mark_marginal_range w S wp z).2) χ).trans_eq
  rw [Finset.expect,card_univ,actual_projected_missing_mass]
  simp [div_eq_inv_mul]

end E138Regularity.PhysicalProbeSampling
