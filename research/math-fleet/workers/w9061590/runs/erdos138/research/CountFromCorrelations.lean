import TelescopeEstimate

namespace OMA.E138Counting

open Finset Erdos138TwoColour

/-- The degree of uniformity required by the registered local problem. -/
def uniformityOrder (k : ℕ) : ℕ := max 2 (if Odd k then k - 2 else k - 1)

theorem count_from_correlations {k p : ℕ} (hk : 3 ≤ k)
    (L : (ZMod p × ZMod p → ℝ) →ₗ[ℝ] ℝ) (δ C : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hC : 0 ≤ C) (u : ZMod p → ℝ) (hu : ∀ z, 0 ≤ δ + u z ∧ δ + u z ≤ 1)
    (bound : ∀ (i : Fin k) (S : Finset (Fin k)), i ∉ S → S.card = uniformityOrder k →
      ∀ g : Fin k → ZMod p → ℝ, (∀ j ∈ S, ∀ z, |g j z| ≤ 1) →
      |L (fun a => u (a.1 + (i.val : ZMod p) * a.2) *
        ∏ j ∈ S, g j (a.1 + (j.val : ZMod p) * a.2))| ≤ C) :
    |L (fun a => colourCount δ (fun j : Fin k => u (a.1 + (j.val : ZMod p) * a.2)) -
      (δ ^ k + (1 - δ) ^ k))| ≤ (k : ℝ)^2 * C := by
  classical
  let F (a : ZMod p × ZMod p) (j : Fin k) := u (a.1 + (j.val : ZMod p) * a.2)
  change |L (fun a => colourCount δ (F a) - _)| ≤ _
  have hkR : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases special : Odd k ∧ 5 ≤ k
  · have hc (m i : Fin k) (hi : i ≠ m) :
        |L (oddCorrelation δ F m i)| ≤ C := by
      let S := (univ.erase i).erase m
      have hiS : i ∉ S := by simp [S]
      have hcS : S.card = uniformityOrder k := by
        rw [show S.card = k - 2 from odd_remaining_count hi]
        simp only [uniformityOrder, if_pos special.1]
        omega
      let g (j : Fin k) (z : ZMod p) := oddFactor δ (fun _ => u z) m i j
      have hg (j : Fin k) (_ : j ∈ S) (z : ZMod p) : |g j z| ≤ 1 :=
        oddFactor_abs_le_one δ (fun _ => u z) hδ (fun _ => hu z) m i j
      have term := bound i S hiS hcS g hg
      change |L (fun a => F a i * ∏ j ∈ S, oddFactor δ (F a) m i j)| ≤ C
      simpa only [F, g, oddFactor, hole] using term
    refine (odd_aggregate_bound special.1 L δ C F hc).trans ?_
    have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    apply mul_le_mul_of_nonneg_right _ hC
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hcast (by positivity)
  · have deg : uniformityOrder k = k - 1 := by
      unfold uniformityOrder
      by_cases ho : Odd k
      · have hsmall : ¬ 5 ≤ k := fun hn => special ⟨ho, hn⟩
        have eq : k = 3 := by
          obtain ⟨t, e⟩ := ho
          omega
        rw [if_pos ho, eq]
        decide
      · simp only [if_neg ho]
        omega
    have hcS (i : Fin k) : (univ.erase i).card = uniformityOrder k := by
      rw [deg]
      simp [card_erase_of_mem]
    have hr (i : Fin k) : |L (redCorrelation δ F i)| ≤ C := by
      let g (j : Fin k) (z : ZMod p) := if j < i then δ + u z else δ
      have hg (j : Fin k) (_ : j ∈ univ.erase i) (z : ZMod p) : |g j z| ≤ 1 :=
        (ordinary_factor_bounds δ (fun _ => u z) hδ (fun _ => hu z) i j).1
      exact bound i (univ.erase i) (by simp) (hcS i) g hg
    have hb (i : Fin k) : |L (blueCorrelation δ F i)| ≤ C := by
      let g (j : Fin k) (z : ZMod p) := if j < i then (1 - δ) - u z else 1 - δ
      have hg (j : Fin k) (_ : j ∈ univ.erase i) (z : ZMod p) : |g j z| ≤ 1 :=
        (ordinary_factor_bounds δ (fun _ => u z) hδ (fun _ => hu z) i j).2
      exact bound i (univ.erase i) (by simp) (hcS i) g hg
    refine (ordinary_aggregate_bound L δ C F hr hb).trans ?_
    apply mul_le_mul_of_nonneg_right _ hC
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ (k : ℝ) - 2 by linarith)]

end OMA.E138Counting
