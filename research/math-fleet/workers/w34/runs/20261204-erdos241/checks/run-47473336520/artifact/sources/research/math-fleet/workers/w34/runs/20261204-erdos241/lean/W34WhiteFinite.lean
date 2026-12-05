import W34WhiteUnrounded
import W34WhiteFiniteAlgebra

/-! # An explicit finite upper bound for the interval B₃ extremal function -/

namespace W34WhiteFinite

theorem finite_count (N : ℕ) (hN : 1 ≤ N) :
    ∀ u : ℕ, 1 ≤ u →
      W34WhiteUnrounded.gamma * (Erdos241.f N 3 : ℝ)^3 * u ≤
        2 * ((N : ℝ) + u) * ((u : ℝ) + (Erdos241.f N 3 : ℝ)^2) :=
  (OMA.B3Energy241.finite_count (γ := W34WhiteUnrounded.gamma)
    (fun B f {_} hL hf => OMA.Energy241.transfer B f hL hf
      (fun _ hg hi hs => W34WhiteUnrounded.unrounded_energy hg hi hs)) N hN).2

theorem optimal_implicit (N : ℕ) (hN : 1 ≤ N) :
    W34WhiteUnrounded.gamma * (Erdos241.f N 3 : ℝ)^3 ≤
      2 * (((N : ℝ)^((1 : ℝ)/6))^3 + (Erdos241.f N 3 : ℝ))^2 + 2 := by
  let x := (N : ℝ)^((1 : ℝ)/6)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx6 : x^6 = (N : ℝ) := by
    dsimp [x]
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := (N : ℝ))
      (Nat.cast_nonneg _) (by decide : 6 ≠ 0)
  apply W34WhiteFiniteAlgebra.optimal_window (x := x) hx (Nat.cast_nonneg _)
  rw [hx6]
  exact finite_count N hN

theorem interval_upper (N : ℕ) (hN : 1 ≤ N) :
    (Erdos241.f N 3 : ℝ) ≤ 1.515464 * (N : ℝ)^((1 : ℝ)/3) +
      1.53109 * (N : ℝ)^((1 : ℝ)/6) + 4 := by
  let x := (N : ℝ)^((1 : ℝ)/6)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx2 : (N : ℝ)^((1 : ℝ)/3) = x^2 := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h := mul_le_mul_of_nonneg_right W34WhiteUnrounded.gamma_interval.1.le
    (show 0 ≤ (Erdos241.f N 3 : ℝ)^3 by positivity)
  rw [hx2]
  exact W34WhiteFiniteAlgebra.cubic_envelope hx (h.trans (optimal_implicit N hN))

end W34WhiteFinite
