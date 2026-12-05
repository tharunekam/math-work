import SingerLagGram

open scoped BigOperators

namespace W91.SingerWeightedGram

theorem stationary_weighted_gram {Ω I : Type*} [Fintype Ω] [Fintype I]
    (mass : Ω → ℝ) (hm : ∀ a, 0≤mass a) (w : I → ℝ)
    (angle : Ω → I → ℝ) (kernel : I → I → ℝ)
    (hk : ∀ i j, kernel i j = ∑ a, mass a*Real.cos (angle a i-angle a j)) :
    0 ≤ ∑ i, ∑ j, w i*w j*kernel i j := by
  have term (i j : I) :
      (∑ a, mass a*(w i*w j*Real.cos (angle a i-angle a j))) =
      w i*w j*kernel i j := by
    rw [hk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  calc
    0 ≤ ∑ a, mass a*(∑ i, ∑ j, w i*w j*Real.cos (angle a i-angle a j)) :=
      Finset.sum_nonneg fun a _ =>
        mul_nonneg (hm a) (W91.SingerLagGram.cosine_gram_nonnegative w (angle a))
    _ = ∑ i, ∑ j, ∑ a, mass a*(w i*w j*Real.cos (angle a i-angle a j)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by simp only [term]

private def tenWeight (i : Fin 10) : ℕ :=
  match i.val with
  | 0 | 9 => 2
  | 1 | 8 => 5
  | 2 | 7 => 7
  | 3 | 6 => 8
  | _ => 9

/-- Autocorrelations of the actual ten integer weights are evaluated once. -/
noncomputable def tenScore (c : ℕ → ℝ) : ℝ :=
  446+2*(427*c 1+378*c 2+312*c 3+238*c 4+165*c 5+
    102*c 6+53*c 7+20*c 8+4*c 9)

set_option maxRecDepth 4096 in
private theorem ten_lag_counts (c : ℕ → ℝ) :
    (∑ i : Fin 10, ∑ j : Fin 10,
      (tenWeight i:ℝ)*(tenWeight j:ℝ)*c (i.val-j.val+(j.val-i.val))) =
    446*c 0+2*(427*c 1+378*c 2+312*c 3+238*c 4+165*c 5+
      102*c 6+53*c 7+20*c 8+4*c 9) := by
  norm_num [Fin.sum_univ_succ,tenWeight] <;> ring

theorem ten_stationary_lags {Ω : Type*} [Fintype Ω]
    (mass : Ω → ℝ) (hm : ∀ a, 0≤mass a)
    (angle : Ω → Fin 10 → ℝ) (c : ℕ → ℝ) (hzero : c 0=1)
    (hstation : ∀ i j : Fin 10, c (i.val-j.val+(j.val-i.val)) =
      ∑ a, mass a*Real.cos (angle a i-angle a j)) :
    0≤tenScore c := by
  have h := stationary_weighted_gram mass hm (fun i => (tenWeight i:ℝ)) angle
    (fun i j : Fin 10 => c (i.val-j.val+(j.val-i.val))) hstation
  rw [ten_lag_counts,hzero,mul_one] at h
  exact h

theorem ten_damped (c : ℕ → ℝ) (b : ℝ) (h₀ : 0≤b) (h₁ : b≤1)
    (hc : 0≤tenScore c) : 0≤tenScore (fun j => b*c j) := by
  have he : tenScore (fun j => b*c j) = 446*(1-b)+b*tenScore c := by
    unfold tenScore
    ring
  rw [he]
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h₁)) (mul_nonneg h₀ hc)

end W91.SingerWeightedGram
