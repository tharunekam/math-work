import MO485909Matrix

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

/-- Small total trace deficit forces a large diagonal entry in every block. -/
theorem exists_large_diagonal (e : Algebra)
    (h : trace (1 - e) < ENNReal.ofReal (1 / 2)) (j : ℕ) :
    ∃ k : Fin (2 ^ j), (1 / 2 : ℝ) < ((e j) k k).re := by
  classical
  have hdim : 0 < (2 : ℝ) ^ j := by positivity
  have hscale : ENNReal.ofReal ((2 : ℝ) ^ j) = (2 : ℝ≥0∞) ^ j := by
    rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have hterm : (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace ((1 - e) j)).re
      < ENNReal.ofReal (1 / 2) :=
    lt_of_le_of_lt (ENNReal.le_tsum (f := fun i : ℕ =>
      (2 ^ i : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace ((1 - e) i)).re) j) h
  have hquot : (Matrix.trace ((1 - e) j)).re / (2 : ℝ) ^ j < 1 / 2 := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
    calc
      ENNReal.ofReal ((Matrix.trace ((1 - e) j)).re / (2 : ℝ) ^ j) =
          ENNReal.ofReal (Matrix.trace ((1 - e) j)).re / ENNReal.ofReal ((2 : ℝ) ^ j) :=
        ENNReal.ofReal_div_of_pos hdim
      _ = (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace ((1 - e) j)).re := by
        rw [hscale, div_eq_mul_inv, mul_comm]
      _ < _ := hterm
  have hdef := (div_lt_iff₀ hdim).mp hquot
  change (Matrix.trace ((1 : Block j) - e j)).re < (1 / 2) * (2 : ℝ) ^ j at hdef
  have hre : ((2 : ℂ) ^ j).re = (2 : ℝ) ^ j := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using Complex.ofReal_re ((2 : ℝ) ^ j)
  have htr : (2 : ℝ) ^ j - (Matrix.trace (e j)).re < (1 / 2) * (2 : ℝ) ^ j := by
    simpa [Matrix.trace_sub, Matrix.trace_one, hre] using hdef
  by_contra! hall
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ j))))
    (fun k _ => hall k)
  have hup : (Matrix.trace (e j)).re ≤ (2 : ℝ) ^ j * (1 / 2) := by
    simpa [Matrix.trace, Complex.re_sum] using hsum
  linarith

/-- The argument applies to every bounded projection, with no diagonality assumption. -/
theorem not_almostUniformlyZero_of_row_bound
    (hrow : ∀ j (k : Fin (2 ^ j)) (e : Algebra), ((e j) k k).re ≤ ‖row j k * e‖) :
    ¬ AlmostUniformlyZero sequence := by
  intro hau
  obtain ⟨e, _, he, hlim⟩ := hau (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨k, hk⟩ := exists_large_diagonal e he N
  have hi := hN (Nat.pair N k.val) (Nat.left_le_pair N k.val)
  have hs : sequence (Nat.pair N k.val) = row N k := by
    unfold sequence
    rw [Nat.unpair_pair]
    exact dif_pos k.isLt
  rw [hs] at hi
  exact (not_lt_of_ge ((hrow N k e).trans hi.le)) hk

theorem sequence_not_almostUniformlyZero : ¬ AlmostUniformlyZero sequence :=
  not_almostUniformlyZero_of_row_bound diag_re_le_row_norm

end OMA.S_mo_485909
