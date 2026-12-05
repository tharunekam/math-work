import FleetHelpers.GiraudDensity
import FleetHelpers.LargeCliquePropagation

/-! Quantitative consequences of Giraud's base case and the balanced-join inequality. -/

namespace FleetHelpers.GiraudJoin

open FleetHelpers.LargeCliqueLimit FleetHelpers.DeficitLimit

theorem constant_le_twenty : normalizedConstant 4 (density 4) ≤ 20 := by
  have h := FleetHelpers.GiraudDensity.giraud (hasDensity 4 5)
  apply (constant_le_point (k := 5) (by decide : 2 ≤ 4) (by decide)).trans
  change (4 : ℝ)^3*(1-density 4 5) ≤ 20
  linarith

theorem deficit_at_quotient (k b : ℕ) (hb : 0 < b) (hbk : 4*b+1 ≤ k) :
    (b : ℝ)^3*(1-density 4 k) ≤ 5/16 := by
  have h := FleetHelpers.BalancedJoin.limit hb (by decide : 2 ≤ 4) (by decide : 4 ≤ 5)
    (hasDensity 4 5) (hasDensity 4 (b*(5-1)+1))
  have hmono := FleetHelpers.BalancedJoin.monotone_limit (show 4 ≤ 4*b+1 by omega) hbk
    (hasDensity 4 (4*b+1)) (hasDensity 4 k)
  have bp : 0 ≤ (b : ℝ)^3 := by positivity
  have g := FleetHelpers.GiraudDensity.giraud (hasDensity 4 5)
  norm_num only [Nat.reduceSub] at h
  rw [Nat.mul_comm b 4] at h
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hmono 1) bp]

/-- Every forbidden clique order at least 33 strictly improves on Sidorenko's general
cyclic lower bound for four-uniform hypergraphs. -/
theorem strict_from_thirtythree (k : ℕ) (hk : 33 ≤ k) : sidorenkoValue 4 k < density 4 k := by
  let q := k-1
  let b := q/4
  have hb : 8 ≤ b := by dsimp [b,q]; omega
  have bq : 4*b+1 ≤ k := by dsimp [b,q]; omega
  have qb : 8*q ≤ 35*b := by dsimp [b,q] at *; omega
  have hs := deficit_at_quotient k b (by omega) bq
  have bpos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have qpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by dsimp [q]; omega)
  have rat : (q : ℝ)/b ≤ 35/8 := by
    apply (div_le_iff₀ bpos).mpr
    have z : 8*(q : ℝ) ≤ 35*(b : ℝ) := by exact_mod_cast qb
    linarith
  have cube := pow_le_pow_left₀ (div_nonneg qpos.le bpos.le) rat 3
  have bound : (q : ℝ)^3 * (5/16) < 27*(b : ℝ)^3 := by
    rw [div_pow] at cube
    have z := (div_le_iff₀ (pow_pos bpos 3)).mp cube
    nlinarith [pow_pos bpos 3]
  change 1-((3 : ℝ)/(q : ℝ))^3 < density 4 k
  rw [div_pow]
  have cmp : (q : ℝ)^3*(1-density 4 k) < 27 := by
    by_contra! fail
    have high := mul_le_mul_of_nonneg_left fail (pow_nonneg bpos.le 3)
    have low := mul_le_mul_of_nonneg_left hs (pow_nonneg qpos.le 3)
    nlinarith
  have quot : 1-density 4 k < (3 : ℝ)^3/(q : ℝ)^3 := by
    apply (lt_div_iff₀ (pow_pos qpos 3)).mpr
    nlinarith
  linarith

end FleetHelpers.GiraudJoin
