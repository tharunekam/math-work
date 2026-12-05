import RamseyCrossing

/-! # The two-colour triple endpoint

Comparison with a positive density is equivalent to a quadratic-exponential
upper bound for the ordinary diagonal Ramsey numbers of triples. The
positive-density estimates are the previously checked Mubayi formalization. -/

namespace Erdos161TripleCriterion

open Filter Asymptotics
open Erdos161Threshold Erdos161Endpoint

noncomputable abbrev F (α : ℝ) (n : ℕ) : ℝ :=
  Hypergraph.balancedColoringThreshold n 3 α

private noncomputable def L (n : ℕ) : ℝ := Real.sqrt (Real.logb 2 n)
private noncomputable def d : ℝ := Real.sqrt (Real.log 2)

private theorem d_pos : 0 < d := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))

private theorem scale_three (n : ℕ) : scale 3 n = L n * d := by
  calc
    _ = Real.sqrt (Real.log n) := by norm_num [scale, Real.sqrt_eq_rpow]
    _ = _ := by
      dsimp [L, d]
      rw [Real.logb, Real.sqrt_div' _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
      exact (div_mul_cancel₀ _ d_pos.ne').symm

private theorem quarter_order : L =Θ[atTop] F (1 / 4) := by
  have upper : Upper 3 (1 / 4) := upper_from_cutoff (by decide) (by norm_num)
    (by norm_num) (fun tm cut => Erdos161Union.threshold_le_of_cutoff (1 / 4) (by norm_num)
      (by norm_num) tm cut)
  obtain ⟨C, _, hu⟩ := upper
  obtain ⟨c, hc, hl⟩ := Erdos161Dominant.lower 3 (by decide) (1 / 4) (by norm_num)
  have hcd : 0 < c * d := mul_pos hc d_pos
  constructor
  · apply isBigO_iff.mpr
    refine ⟨1 / (c * d), ?_⟩
    filter_upwards [hl] with n hn
    have low : c * scale 3 n ≤ F (1 / 4) n := by
      apply lower_of_obstruction
      intro col
      obtain ⟨X, hX, b, hbad⟩ := hn col
      exact ⟨X, hX, fun h => (not_lt_of_ge (h b).2) hbad⟩
    rw [scale_three] at low
    have lhs : 0 ≤ L n := Real.sqrt_nonneg _
    have rhs : 0 ≤ F (1 / 4) n := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg lhs, abs_of_nonneg rhs]
    calc
      L n = (c * (L n * d)) / (c * d) := by
        field_simp [hc.ne', d_pos.ne']
      _ ≤ F (1 / 4) n / (c * d) := div_le_div_of_nonneg_right low hcd.le
      _ = _ := by ring
  · apply isBigO_iff.mpr
    refine ⟨C * d, ?_⟩
    filter_upwards [hu] with n hn
    have lhs : 0 ≤ F (1 / 4) n := Nat.cast_nonneg _
    have rhs : 0 ≤ L n := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg lhs, abs_of_nonneg rhs]
    calc
      F (1 / 4) n ≤ C * scale 3 n := hn
      _ = _ := by rw [scale_three]; ring

private theorem zero_le_quarter (n : ℕ) : F 0 n ≤ F (1 / 4) n := by
  obtain ⟨col, spec⟩ := attaining n 3 (1 / 4)
  apply Nat.cast_le.mpr
  apply Nat.sInf_le
  exact ⟨col, fun X hX b => ⟨(spec X hX b).1, by simp⟩⟩

private theorem zero_threshold_pos (n : ℕ) :
    0 < Hypergraph.balancedColoringThreshold n 3 0 := by
  apply (ramseyOn_iff_lt_threshold n 3 0).mp
  intro col
  refine ⟨∅, by simp, false, ?_⟩
  simp

private theorem endpoint_bigO_iff :
    (L =O[atTop] F 0) ↔ ∃ D : ℕ, ∀ n, 0 < n →
      L n < ((D * (Hypergraph.balancedColoringThreshold n 3 0 + 1) : ℕ) : ℝ) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := isBigO_iff.mp h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
    obtain ⟨D, hD⟩ := exists_nat_gt (max c (L (max N 1)))
    have hcD : c ≤ (D : ℝ) := (le_max_left _ _).trans hD.le
    have hLD : L (max N 1) < (D : ℝ) := (le_max_right _ _).trans_lt hD
    have hDpos : 0 < (D : ℝ) := (Real.sqrt_nonneg _).trans_lt hLD
    refine ⟨D, fun n hn => ?_⟩
    push_cast
    change L n < (D : ℝ) * (F 0 n + 1)
    have hf : 0 ≤ F 0 n := Nat.cast_nonneg _
    by_cases hnN : N ≤ n
    · have hh := hN n hnN
      have hl : 0 ≤ L n := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl,
        abs_of_nonneg hf] at hh
      calc
        L n ≤ c * F 0 n := hh
        _ ≤ (D : ℝ) * F 0 n := mul_le_mul_of_nonneg_right hcD hf
        _ < _ := by linarith
    · have hm : n ≤ max N 1 := (Nat.le_of_lt (by omega : n < N)).trans (le_max_left _ _)
      have hL : L n ≤ L (max N 1) := Real.sqrt_le_sqrt
        (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
          (by exact_mod_cast hn) (by exact_mod_cast hm))
      exact (hL.trans_lt hLD).trans_le (by nlinarith [mul_nonneg hDpos.le hf])
  · rintro ⟨D, h⟩
    apply isBigO_iff.mpr
    refine ⟨2 * (D : ℝ), Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have H := (h n (by omega)).le
    push_cast at H
    change L n ≤ (D : ℝ) * (F 0 n + 1) at H
    have hf : 1 ≤ F 0 n := by
      exact_mod_cast (show 1 ≤ Hypergraph.balancedColoringThreshold n 3 0 by
        have := zero_threshold_pos n
        omega)
    have hl : 0 ≤ L n := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl,
      abs_of_nonneg (by linarith : 0 ≤ F 0 n)]
    have hprod : 0 ≤ (D : ℝ) * (F 0 n - 1) :=
      mul_nonneg (Nat.cast_nonneg D) (sub_nonneg.mpr hf)
    nlinarith only [H, hprod]

/-- The mixed zero/positive comparison for triples holds if and only if the
diagonal two-colour triple Ramsey number admits a quadratic exponent bound. -/
theorem mixed_pair_iff_quadratic_ramsey :
    (F 0 =Θ[atTop] F (1 / 4)) ↔
      ∃ C K : ℕ, ∀ k ≥ K, Combinatorics.hypergraphRamsey 3 k ≤ 2 ^ (C * (k + 1)) ^ 2 := by
  have orders : (F 0 =Θ[atTop] F (1 / 4)) ↔ L =O[atTop] F 0 := by
    constructor
    · intro h
      exact quarter_order.1.trans h.2
    · intro h
      refine ⟨isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall (fun n => ?_)⟩,
        quarter_order.2.trans h⟩
      simpa only [F, Real.norm_natCast, one_mul] using zero_le_quarter n
  exact orders.trans (endpoint_bigO_iff.trans triples_ramsey_envelope_iff_real_endpoint.symm)

end Erdos161TripleCriterion

#print axioms Erdos161TripleCriterion.mixed_pair_iff_quadratic_ramsey
