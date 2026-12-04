import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.W35

-- The proof uses no primality or search assumptions: locating the unique
-- admissible power of two depends only on these two abundance bounds.
theorem w35_forest_budget_index {d b g : ℕ} {r : ℚ}
    (hd : 2 ≤ d) (hg0 : 1 ≤ g) (hg3 : g ≤ 3)
    (h1 : 1 ≤ r) (h2 : r ≤ 125 / 64)
    (hF : ((2 : ℚ)^d + 1) * r = 2^b * 5^g) : b + 2*g = d := by
  have hX : (4 : ℚ) ≤ 2^d := by
    calc (4 : ℚ) = 2^2 := by norm_num
         _ ≤ 2^d := pow_le_pow_right₀ (by norm_num) hd
  have hg : (5 / 4 : ℚ) * 2^(2*g) ≤ 5^g ∧ (5 : ℚ)^g < 2 * 2^(2*g) := by
    interval_cases g <;> norm_num
  have hb : (0 : ℚ) < 2^b := by positivity
  have hX' : (0 : ℚ) < 2^d+1 := by positivity
  rcases lt_trichotomy (b + 2*g) d with hl | he | hh
  · have hy : (2 : ℚ)^(b+2*g+1) ≤ 2^d := pow_le_pow_right₀ (by norm_num) hl
    rw [pow_succ, pow_add] at hy
    have hlt := mul_lt_mul_of_pos_left hg.2 hb
    have hone := mul_le_mul_of_nonneg_left h1 hX'.le
    nlinarith only [hF, hy, hlt, hone]
  · exact he
  · have hy : (2 : ℚ)^(d+1) ≤ 2^(b+2*g) := pow_le_pow_right₀ (by norm_num) hh
    rw [pow_succ, pow_add] at hy
    have hlo := mul_le_mul_of_nonneg_left hg.1 hb.le
    have hhi := mul_le_mul_of_nonneg_left h2 hX'.le
    nlinarith only [hF, hy, hlo, hhi, hX]

theorem w35_forest_ratio_one {d b : ℕ} {r : ℚ} (hb : b+2=d)
    (hF : ((2 : ℚ)^d+1)*r = 2^b*5) :
    r = 5*2^d / (4*((2 : ℚ)^d+1)) := by
  have hD : (2 : ℚ)^d = 2^b*4 := by rw [← hb, pow_add]; norm_num
  apply (eq_div_iff (by positivity)).2
  nlinarith only [hF, hD]

theorem w35_forest_complement_ratios {d b g : ℕ} {r s M : ℚ}
    (h2 : g = 2 ∨ g = 3) (hb : b+2*g=d) (hM : 0 < M)
    (hF : ((2 : ℚ)^d+1)*r = 2^b*5^g)
    (hTotal : (M+1)*r*s = 125*M/64) :
    (g=2 → s = 5*((2 : ℚ)^d+1)*M/(4*(2^d)*(M+1))) ∧
    (g=3 → s = ((2 : ℚ)^d+1)*M/(2^d*(M+1))) := by
  have hD : (2 : ℚ)^d = 2^b*2^(2*g) := by rw [← hb, pow_add]
  have hmul := congrArg (fun x : ℚ => x*((2 : ℚ)^d+1)) hTotal
  constructor
  · intro h; subst g
    norm_num at hD hF
    have hmixed : (M+1)*(((2:ℚ)^d+1)*r)*s = (M+1)*(2^b*25)*s :=
      congrArg (fun x : ℚ => (M+1)*x*s) hF
    apply (eq_div_iff (by positivity)).2
    rw [hD] at hmul hmixed ⊢
    linear_combination (64/25 : ℚ) * (hmul - hmixed)
  · intro h; subst g
    norm_num at hD hF
    have hmixed : (M+1)*(((2:ℚ)^d+1)*r)*s = (M+1)*(2^b*125)*s :=
      congrArg (fun x : ℚ => (M+1)*x*s) hF
    apply (eq_div_iff (by positivity)).2
    rw [hD] at hmul hmixed ⊢
    linear_combination (64/125 : ℚ) * (hmul - hmixed)

-- This is the scalar contradiction used after the leaf estimate. The
-- lower bound m≥3d can be weakened to m≥2d when 2^d>3.
theorem w35_forest_tail_strict {D M : ℚ} (hD : 4 ≤ D) (hM : D^2 ≤ M) :
    2*D/(2*D-1) < (D+1)*M/(D*(M+1)) := by
  have hDp : 0 < D := by linarith
  have hMp : 0 < M := by nlinarith [sq_nonneg (D-2)]
  rw [div_lt_div_iff₀ (by linarith) (mul_pos hDp (by linarith))]
  have h0 : 0 ≤ (D-1)*(M-D^2) := mul_nonneg (by linarith) (by linarith)
  have h1 : 0 < D^2*(D-3) := mul_pos (sq_pos_of_pos hDp) (by linarith)
  nlinarith only [h0, h1]

end OMA.W35
