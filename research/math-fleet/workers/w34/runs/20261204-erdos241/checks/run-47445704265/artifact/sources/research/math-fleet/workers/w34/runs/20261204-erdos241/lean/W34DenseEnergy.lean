import W34ResidualInterval

/-! # An interval-weighted bound on every nonzero balanced six-sum fiber -/

open scoped BigOperators

namespace W34DenseEnergy

open W34Signed W34Difference W34R4Interval W34Energy W34EnergyNormalize W34ResidualInterval

def residual (t : ℤ) (p : ℕ × ℕ) : ℤ := (p.2:ℤ) - (p.1:ℤ) + t

theorem exceptional_pairs_le_r4 (A : Finset ℕ) (t : ℤ) :
    ((A ×ˢ A).filter (fun p => residual t p ∈ differenceSet A)).card ≤ r4 A t := by
  let π := fun v : Quad => (v.1.1, v.2.1)
  have hsub : (A ×ˢ A).filter (fun p => residual t p ∈ differenceSet A) ⊆
      (quadFiber A t).image π := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp,hd⟩
    rcases Finset.mem_product.mp hp with ⟨h₁,h₂⟩
    rcases mem_differenceSet.mp hd with ⟨a,ha,b,hb,he⟩
    refine Finset.mem_image.mpr ⟨((p.1,a),(p.2,b)), ?_, ?_⟩
    · apply mem_quadFiber.mpr
      refine ⟨h₁,ha,h₂,hb,?_⟩
      change (p.1:ℤ)+(a:ℤ)-(p.2:ℤ)-(b:ℤ) = t
      dsimp only [residual] at he
      omega
    · exact Prod.ext rfl rfl
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem zero_residual_pairs_le_one {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ} (ht : t ≠ 0) :
    ((A ×ˢ A).filter (fun p => residual t p=0)).card ≤ 1 := by
  have heq : (A ×ˢ A).filter (fun p => residual t p=0) =
      (A ×ˢ A).filter (fun p : ℕ × ℕ => (p.2:ℤ)-(p.1:ℤ) = -t) := by
    apply Finset.filter_congr
    intro p _
    dsimp only [residual]
    omega
  rw [heq]
  change differenceMultiplicity A (-t) ≤ 1
  by_cases hd : -t ∈ differenceSet A
  · rw [differenceMultiplicity_of_mem_nonzero hB3 hd (by omega)]
  · have hempty : (A ×ˢ A).filter (fun p : ℕ × ℕ => (p.2:ℤ)-(p.1:ℤ) = -t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp,he⟩
      rcases Finset.mem_product.mp hp with ⟨h₁,h₂⟩
      exact hd (mem_differenceSet.mpr ⟨p.2,h₂,p.1,h₁,he⟩)
    simp [differenceMultiplicity, hempty]

theorem energy6_nonzero_interval_bound {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ} (ht : t ≠ 0)
    (L U : ℝ) (hLU : L<U) (hpos : ∀ x ∈ A, L ≤ (x:ℝ) ∧ (x:ℝ) ≤ U) :
    (energy6 A t:ℝ) ≤
      (∑ p ∈ A ×ˢ A, kernel (A.card:ℝ) (U-L) (residual t p)) + 18*(A.card:ℝ)^2 := by
  let P := A ×ˢ A
  have hD : ((P.filter (fun p => residual t p ∈ differenceSet A)).card:ℝ) ≤ 4*(A.card:ℝ) := by
    exact_mod_cast (exceptional_pairs_le_r4 A t).trans (r4_nonzero_le_four_card hB3 ht)
  have hZ : ((P.filter (fun p => residual t p=0)).card:ℝ) ≤ 1 := by
    exact_mod_cast zero_residual_pairs_le_one hB3 ht
  have hsum := weighted_r4_family hB3 L U hLU hpos P (residual t)
  have hDmul := mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*(A.card:ℝ) by positivity)
  have hZmul := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2*(A.card:ℝ)^2 by positivity)
  rw [energy6_eq_sum_pairs, Nat.cast_sum]
  change (∑ p ∈ P, (r4 A (residual t p):ℝ)) ≤
    (∑ p ∈ P, kernel (A.card:ℝ) (U-L) (residual t p)) + 18*(A.card:ℝ)^2
  nlinarith only [hsum,hDmul,hZmul]

end W34DenseEnergy
