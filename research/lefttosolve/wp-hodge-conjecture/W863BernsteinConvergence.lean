import W863BernsteinConcentration
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-! A modulus estimate and uniform convergence of ordered-word Bernstein
approximation for continuous vector-valued functions on the barycentric simplex. -/

namespace W863BernsteinConvergence

open OMA.S_wp_hodge_conjecture W863Bernstein W863BernsteinMoments
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The error is bounded by the oscillation inside the ball and the tail
weight times a global bound on the oscillation. -/
theorem error_le {d m : ℕ} (hm : 0 < m) (f : BarySimplex d → E) (x : BarySimplex d)
    {δ ε M : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (nearby : ∀ y, dist y x < δ → ‖f y - f x‖ ≤ ε)
    (bounded : ∀ y, ‖f y - f x‖ ≤ M) :
    ‖value hm f x - f x‖ ≤ ε + M / ((m : ℝ) * δ^2) := by
  classical
  let far (w : Fin m → Fin (d+1)) := δ ≤ dist (node hm w) x
  have diff : (∑ w : Fin m → Fin (d+1), weight x w • (f (node hm w) - f x)) =
      value hm f x - f x := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sum_weight (m := m) x, one_smul, value]
  have term (w : Fin m → Fin (d+1)) :
      ‖weight x w • (f (node hm w) - f x)‖ ≤
        weight x w * ε + (if far w then weight x w * M else 0) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg x w)]
    by_cases h : far w
    · rw [if_pos h]
      exact (mul_le_mul_of_nonneg_left (bounded _) (weight_nonneg x w)).trans
        (le_add_of_nonneg_left (mul_nonneg (weight_nonneg x w) hε))
    · rw [if_neg h, add_zero]
      exact mul_le_mul_of_nonneg_left (nearby _ (lt_of_not_ge h)) (weight_nonneg x w)
  calc
    ‖value hm f x - f x‖ = ‖∑ w : Fin m → Fin (d+1), weight x w • (f (node hm w) - f x)‖ :=
      congrArg (fun z : E => ‖z‖) diff.symm
    _ ≤ ∑ w : Fin m → Fin (d+1), ‖weight x w • (f (node hm w) - f x)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ w : Fin m → Fin (d+1), (weight x w * ε + if far w then weight x w * M else 0) :=
      Finset.sum_le_sum fun w _ => term w
    _ = ε + (∑ w ∈ Finset.univ.filter far, weight x w) * M := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weight (m := m) x,
        one_mul, Finset.sum_mul, Finset.sum_filter]
    _ ≤ ε + (1 / ((m : ℝ) * δ^2)) * M :=
      add_le_add (le_refl ε) (mul_le_mul_of_nonneg_right (far_weight hm x hδ) hM)
    _ = ε + M / ((m : ℝ) * δ^2) := by ring

/-- One approximation degree works for every point of the simplex. -/
theorem uniform {d : ℕ} (f : BarySimplex d → E) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : BarySimplex d,
      ‖value (Nat.zero_lt_succ n) f x - f x‖ < ε := by
  have he := half_pos hε
  obtain ⟨δ, hδ, osc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) he
  let M := Metric.diam (Set.range f)
  have hM : 0 ≤ M := Metric.diam_nonneg
  have diameter (x y : BarySimplex d) : ‖f y - f x‖ ≤ M := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (isCompact_range hf).isBounded
      (Set.mem_range_self y) (Set.mem_range_self x)
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (δ^2 * (ε / 2)))
  refine ⟨N, fun n hn x => ?_⟩
  have hn' : (N : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast hn.trans (Nat.le_succ n)
  have pos : (0 : ℝ) < (n+1 : ℕ) := by positivity
  have small : M / (((n+1 : ℕ) : ℝ) * δ^2) < ε / 2 := by
    apply (div_lt_iff₀ (mul_pos pos (sq_pos_of_pos hδ))).2
    have h := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hδ) he)).1 (hN.trans_le hn')
    exact h.trans_eq (by ring)
  have estimate := error_le (Nat.zero_lt_succ n) f x hδ he.le hM
    (fun y hy => by simpa only [dist_eq_norm] using (osc hy).le) (diameter x)
  exact estimate.trans_lt (by linarith only [small])

end W863BernsteinConvergence
