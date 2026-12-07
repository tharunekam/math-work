import CubicInverseCore

namespace E138Regularity.Higher

open scoped BigOperators

/-- A locally additive function on the successive steps of a one-character
interval is fixed by its value at one increment. -/
theorem rank_one_interval_telescope {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (q : G) (f : G → H) (N : ℕ) (at_zero : f 0 = 0)
    (step : ∀ j : ℕ, j < N → f (j • q + q) = f (j • q) + f q) :
    ∀ j : ℕ, j ≤ N → f (j • q) = j • f q := by
  intro j
  induction j with
  | zero => simp [at_zero]
  | succ j ih =>
      intro hj
      have lt : j < N := by omega
      simpa only [succ_nsmul] using (step j lt).trans
        (congrArg (fun x => x + f q) (ih (Nat.le_of_lt lt)))

/-- A genuine agreement in the local rank-one chart therefore gives an
ordinary affine law in the physical field coordinate on a translated interval. -/
theorem ordinary_affine_from_rank_one_window {K : Type*} [Field K]
    (q u v : K) (hq : q ≠ 0) (f : K → K) (N : ℕ)
    (marked : ℕ → Prop) (value : ℕ → K) (at_zero : f 0 = 0)
    (step : ∀ j : ℕ, j < N → f (j • q + q) = f (j • q) + f q)
    (agreement : ∀ j : ℕ, j ≤ N → marked j → value j - v = f (j • q)) :
    ∃ a b : K, ∀ j : ℕ, j ≤ N → marked j → value j = a * (u + j • q) + b := by
  refine ⟨f q / q, v - (f q / q) * u, ?_⟩
  intro j hj hm
  have line := rank_one_interval_telescope q f N at_zero step j hj
  have eqn := agreement j hj hm
  rw [line, nsmul_eq_mul] at eqn
  rw [nsmul_eq_mul]
  have cancel : f q / q * q = f q := div_mul_cancel₀ _ hq
  linear_combination eqn - (j : K) * cancel

/-- The near-law on the original marked mixture selects an individual true
component whenever the eligible diagonal 16-tuples carry a quarter of the
physical collision mass. -/
theorem select_good_diagonal_component {I : Type*} (s : Finset I)
    (mass bad : I → ℝ) (eta total : ℝ) (he : 0 < eta)
    (heavy : total / 4 < ∑ i ∈ s, mass i)
    (budget : ∑ i ∈ s, bad i ≤ eta * total) :
    ∃ i ∈ s, bad i < 4 * eta * mass i := by
  classical
  by_contra! hn
  have sum_le : (4 * eta) * (∑ i ∈ s, mass i) ≤ ∑ i ∈ s, bad i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => hn i hi)
  have strict := mul_lt_mul_of_pos_left heavy (by positivity : 0 < 4 * eta)
  nlinarith

end E138Regularity.Higher
