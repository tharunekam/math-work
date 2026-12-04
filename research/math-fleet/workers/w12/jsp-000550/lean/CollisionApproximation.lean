import IntervalDefect
import CenteredFiveBound
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! From the official interval LCM to rational approximation at length five. -/

namespace JSP550Collision

open JSP550Defect JSP550CenteredFive Finset

def admissible (r : ℝ) : Prop :=
  r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 12 ∨ r = 3/2 ∨ r = 4/3

noncomputable def fifthRoot (r : ℝ) : ℝ := r ^ (1/5 : ℝ)

private theorem cast_product (n : ℕ) :
    centered ((n:ℝ)+3) = (blockProduct n 5 : ℝ) := by
  simp [centered, blockProduct]
  ring

private theorem collision_ratio {n m : ℕ} (hnm : n < m) (heq : lcmInterval m 5 = lcmInterval n 5) :
    ∃ r : ℝ, admissible r ∧ centered ((m:ℝ)+3) = r * centered ((n:ℝ)+3) := by
  simp only [cast_product]
  rcases five_collision_equations hnm heq with h | h | h | h | h | h | h
  · exact ⟨2, by norm_num [admissible], by exact_mod_cast h⟩
  · exact ⟨3, by norm_num [admissible], by exact_mod_cast h⟩
  · exact ⟨4, by norm_num [admissible], by exact_mod_cast h⟩
  · exact ⟨6, by norm_num [admissible], by exact_mod_cast h⟩
  · exact ⟨12, by norm_num [admissible], by exact_mod_cast h⟩
  · refine ⟨3/2, by norm_num [admissible], ?_⟩
    have h' : 2 * (blockProduct m 5 : ℝ) = 3 * (blockProduct n 5 : ℝ) := by exact_mod_cast h
    linarith
  · refine ⟨4/3, by norm_num [admissible], ?_⟩
    have h' : 3 * (blockProduct m 5 : ℝ) = 4 * (blockProduct n 5 : ℝ) := by exact_mod_cast h
    linarith

theorem admissible_root_spec {r : ℝ} (hr : admissible r) :
    Irrational (fifthRoot r) ∧ 1 < fifthRoot r ∧ fifthRoot r < 5/3 ∧ (fifthRoot r)^5 = r := by
  have hpos : 0 < r := by rcases hr with h|h|h|h|h|h|h <;> rw [h] <;> norm_num
  have hrlo : 1 < r := by rcases hr with h|h|h|h|h|h|h <;> rw [h] <;> norm_num
  have hrhi : r < (5/3 : ℝ)^5 := by rcases hr with h|h|h|h|h|h|h <;> rw [h] <;> norm_num
  have hp : 0 < fifthRoot r := Real.rpow_pos_of_pos hpos _
  have hpow : (fifthRoot r)^5 = r := by
    simpa [fifthRoot, one_div] using Real.rpow_inv_natCast_pow (n := 5) hpos.le (by decide)
  refine ⟨?_, ?_, ?_, hpow⟩
  · rcases hr with h|h|h|h|h|h|h <;> rw [h] <;> norm_num [fifthRoot]
  · apply lt_of_pow_lt_pow_left₀ 5 hp.le
    simpa only [one_pow, hpow] using hrlo
  · apply lt_of_pow_lt_pow_left₀ 5 (by norm_num)
    simpa only [hpow] using hrhi

/-- At length five, the original equality implies strict approximation from
below to one of seven explicit irrational roots for all natural starts. -/
theorem collision_approximation {n m : ℕ} (hnm : n < m) (heq : lcmInterval m 5 = lcmInterval n 5) :
    ∃ r : ℝ, admissible r ∧ Irrational (fifthRoot r) ∧
      0 < fifthRoot r - ((m:ℝ)+3)/((n:ℝ)+3) ∧
      fifthRoot r - ((m:ℝ)+3)/((n:ℝ)+3) < 2/((n:ℝ)+3)^2 := by
  obtain ⟨r, hr, hcen⟩ := collision_ratio hnm heq
  obtain ⟨hirr, hlo, hhi, hpow⟩ := admissible_root_spec hr
  have hx : (3:ℝ) ≤ (n:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨r, hr, hirr, centered_five_approximation hx ?_
    (zero_lt_one.trans hlo) hhi (by rw [hpow]; exact hcen)⟩
  exact_mod_cast (show n+3 < m+3 by omega)

def direction (n m : ℕ) : ℚ := mkRat (m+3 : ℕ) (n+3)

theorem direction_den (n m : ℕ) :
    (direction n m).den = (n+3)/((n+3).gcd (m+3)) := by
  rw [direction, Rat.den_mkRat, if_neg (by omega)]
  rfl

private theorem direction_cast (n m : ℕ) :
    (direction n m : ℝ) = ((m:ℝ)+3)/((n:ℝ)+3) := by
  simp [direction, Rat.mkRat_eq_div]

/-- If the two centers have a nontrivial common factor, their reduced ratio
is a regular continued-fraction convergent of one of the seven roots. -/
theorem collision_convergent_of_gcd {n m : ℕ} (hnm : n < m)
    (heq : lcmInterval m 5 = lcmInterval n 5) (hg : 2 ≤ (n+3).gcd (m+3)) :
    ∃ r : ℝ, admissible r ∧ Irrational (fifthRoot r) ∧
      ∃ j : ℕ, direction n m = (fifthRoot r).convergent j := by
  obtain ⟨r, hr, hirr, hpos, herr⟩ := collision_approximation hnm heq
  set q := direction n m
  have hden := direction_den n m
  change q.den = _ at hden
  have hgcd : q.den * (n+3).gcd (m+3) = n+3 := by
    rw [hden, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hd : 2*q.den ≤ n+3 := by
    calc
      2*q.den ≤ (n+3).gcd (m+3) * q.den := Nat.mul_le_mul_right _ hg
      _ = n+3 := (Nat.mul_comm _ _).trans hgcd
  have hdx : (2:ℝ)*(q.den:ℝ) ≤ (n:ℝ)+3 := by exact_mod_cast hd
  have hdpos : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  have hnpos : 0 < (n:ℝ)+3 := by positivity
  have hfrac : 2/((n:ℝ)+3)^2 ≤ 1/(2*(q.den:ℝ)^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg ((n:ℝ)+3-2*(q.den:ℝ)),
      mul_nonneg (sub_nonneg.mpr hdx) (show 0 ≤ 2*(q.den:ℝ) by positivity)]
  refine ⟨r, hr, hirr, Real.exists_rat_eq_convergent ?_⟩
  rw [direction_cast, abs_of_pos hpos]
  exact herr.trans_le hfrac

#print axioms admissible_root_spec
#print axioms collision_approximation
#print axioms direction_den
#print axioms collision_convergent_of_gcd

end JSP550Collision
