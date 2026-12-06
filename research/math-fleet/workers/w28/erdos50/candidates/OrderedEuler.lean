import Mathlib

/-! Ordered-product comparison for the sharp rational gap in the Erdős 50 notes.
    Mathematical result: Pace Nielsen, Math. Comp. 84 (2015), Lemma 1.2.
    This proof uses log t ≤ t − 1 and finite summation by parts. -/

namespace MathFleet.W28.OrderedEuler

private noncomputable def factor (p : ℝ) := (p - 1) / p

private theorem factor_pos {p : ℝ} (h : 1 < p) : 0 < factor p :=
  div_pos (sub_pos.mpr h) (by linarith)

private theorem log_tangent {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    (Real.log p - Real.log q) / (p - 1) ≤
      Real.log (factor p) - Real.log (factor q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hx := Real.log_le_sub_one_of_pos (div_pos (factor_pos hq) (factor_pos hp))
  have hy := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  have avg : (p - 1) * (factor q / factor p - 1) + (p / q - 1) = 0 := by
    unfold factor
    field_simp [hp0.ne', hq0.ne', hpm.ne'] <;> ring
  have h := add_le_add (mul_le_mul_of_nonneg_left hx hpm.le) hy
  rw [avg, Real.log_div (factor_pos hq).ne' (factor_pos hp).ne',
    Real.log_div hp0.ne' hq0.ne'] at h
  apply (div_le_iff₀ hpm).2
  nlinarith only [h]

private theorem weighted_prefix (z w : ℕ → ℝ) (n : ℕ) (hw : Antitone w)
    (hz : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, z i) :
    w n * (∑ i ∈ Finset.range n, z i) ≤ ∑ i ∈ Finset.range n, w i * z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hold := ih (fun k hk => hz k (by omega))
    have hnew := mul_le_mul_of_nonneg_right (hw (Nat.le_succ n)) (hz (n+1) le_rfl)
    refine hnew.trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    exact add_le_add hold le_rfl

private theorem log_product (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (n : ℕ) :
    Real.log (∏ i ∈ Finset.range n, u i) = ∑ i ∈ Finset.range n, Real.log (u i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.log_mul
      (ne_of_gt (Finset.prod_pos fun i _ => hu i)) (hu n).ne', ih]

/-- Prefix product dominance reverses the total loss from the Euler factors.
The reference bases can be arbitrary positive reals greater than one. -/
theorem prefix_product_euler_comparison (n : ℕ) (p q : ℕ → ℝ)
    (hp : ∀ i, 1 < p i) (hq : ∀ i, 1 < q i) (hs : Monotone p)
    (hprefix : ∀ k ≤ n, (∏ i ∈ Finset.range k, q i) ≤ ∏ i ∈ Finset.range k, p i) :
    (∏ i ∈ Finset.range n, ((q i - 1) / q i)) ≤
      ∏ i ∈ Finset.range n, ((p i - 1) / p i) := by
  let z (i : ℕ) := Real.log (p i) - Real.log (q i)
  let w (i : ℕ) := 1 / (p i - 1)
  have hpp (i : ℕ) : 0 < p i := lt_trans zero_lt_one (hp i)
  have hqq (i : ℕ) : 0 < q i := lt_trans zero_lt_one (hq i)
  have hz (k : ℕ) (hk : k ≤ n) : 0 ≤ ∑ i ∈ Finset.range k, z i := by
    dsimp only [z]
    rw [Finset.sum_sub_distrib, ← log_product p hpp, ← log_product q hqq]
    exact sub_nonneg.mpr (Real.log_le_log (Finset.prod_pos fun i _ => hqq i) (hprefix k hk))
  have hw : Antitone w := fun i j h => one_div_le_one_div_of_le
    (sub_pos.mpr (hp i)) (sub_le_sub_right (hs h) 1)
  have pos : 0 ≤ ∑ i ∈ Finset.range n, w i * z i :=
    (mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr (hp n).le)) (hz n le_rfl)).trans
      (weighted_prefix z w n hw hz)
  have comparison : (∑ i ∈ Finset.range n, w i * z i) ≤
      ∑ i ∈ Finset.range n, (Real.log (factor (p i)) - Real.log (factor (q i))) := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [w, z, div_eq_mul_inv, one_mul, mul_comm] using log_tangent (hp i) (hq i)
  have finalLog := pos.trans comparison
  rw [Finset.sum_sub_distrib, ← log_product (fun i => factor (p i)) (fun i => factor_pos (hp i)),
    ← log_product (fun i => factor (q i)) (fun i => factor_pos (hq i))] at finalLog
  exact (Real.log_le_log_iff (Finset.prod_pos fun i _ => factor_pos (hq i))
    (Finset.prod_pos fun i _ => factor_pos (hp i))).mp (sub_nonneg.mp finalLog)

end MathFleet.W28.OrderedEuler
