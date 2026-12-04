import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Rational edge lemmas for finite residue-table path potentials. These are
the coefficient inequalities described in GlobalResiduePotential.md.
No table, prime-path classification, concrete search certificate, or exact
catalog target is assumed here. The surrounding path-bound framework is
credited to the accepted Erdos1052 reductions and @nocluetoday PR #52334.
-/

namespace SevenResiduePotential

def coefficientWeight (q a : ℚ) : ℚ := (q + 1) / (q - a)

theorem coefficientWeight_den_pos {q a : ℚ} (hq : 2 ≤ q) (ha : a ≤ 1) :
    0 < q - a := by linarith

theorem coefficientWeight_bounds {q a : ℚ} (hq : 2 ≤ q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 + 1 / q ≤ coefficientWeight q a ∧
      coefficientWeight q a ≤ (q + 1) / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have hda := coefficientWeight_den_pos hq ha1
  have hd1 : 0 < q - 1 := by linarith
  have he : 1 + 1 / q = (q + 1) / q := by
    rw [add_div, div_self (ne_of_gt hq0)]
  unfold coefficientWeight
  constructor
  · rw [he, div_le_div_iff₀ hq0 hda]
    nlinarith [mul_nonneg (by linarith : 0 ≤ q + 1) ha0]
  · rw [div_le_div_iff₀ hda hd1]
    nlinarith [mul_nonneg (by linarith : 0 ≤ q + 1)
      (by linarith : 0 ≤ 1 - a)]

theorem coefficientWeight_one {q a : ℚ} (hq : 2 ≤ q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 1 ≤ coefficientWeight q a := by
  have hfrac : 0 ≤ 1 / q := div_nonneg (by decide) (by linarith)
  linarith [(coefficientWeight_bounds hq ha0 ha1).1]

theorem coefficientWeight_mono {q a b : ℚ} (hq : 2 ≤ q)
    (hab : a ≤ b) (hb : b ≤ 1) :
    coefficientWeight q a ≤ coefficientWeight q b := by
  unfold coefficientWeight
  rw [div_le_div_iff₀ (coefficientWeight_den_pos hq (hab.trans hb))
    (coefficientWeight_den_pos hq hb)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ q + 1)
    (by linarith : 0 ≤ b - a)]

theorem coefficientWeight_step {q p m a b : ℚ}
    (hq : 2 ≤ q) (hp : 2 ≤ p) (ha : a ≤ 1) (hb : b ≤ 1)
    (he : p + 1 = m * q) (hcoeff : 1 + b ≤ m * a) :
    (1 + 1 / q) * coefficientWeight p b ≤ coefficientWeight q a := by
  have hq0 : 0 < q := by linarith
  have hdp := coefficientWeight_den_pos hp hb
  have hdq := coefficientWeight_den_pos hq ha
  have hfactor : 1 + 1 / q = (q + 1) / q := by
    rw [add_div, div_self (ne_of_gt hq0)]
  unfold coefficientWeight
  rw [hfactor, div_mul_div_comm, div_le_div_iff₀ (mul_pos hq0 hdp) hdq]
  have hep : p = m * q - 1 := by linarith
  rw [hep]
  nlinarith only [mul_nonneg (by positivity : 0 ≤ q * (q + 1))
    (by linarith : 0 ≤ m * a - (1 + b))]

theorem coefficient_tail_guard {a b m k : ℚ} (hk : 0 < k)
    (hkm : k ≤ m) (ha : 2 / k ≤ a) (hb : b ≤ 1) :
    1 + b ≤ m * a := by
  have hka : 2 ≤ a * k := (div_le_iff₀ hk).mp ha
  have ha0 : 0 ≤ a := by
    have : 0 < 2 / k := div_pos (by decide) hk
    linarith
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hkm)]

theorem min_preserves_step {f g : ℕ → ℚ} {q p : ℕ} {c : ℚ}
    (hc : 0 ≤ c) (hf : c * f p ≤ f q) (hg : c * g p ≤ g q) :
    c * min (f p) (g p) ≤ min (f q) (g q) := by
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hc).trans hf
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hc).trans hg

theorem min_preserves_lower_bound {u v l : ℚ} (hu : l ≤ u) (hv : l ≤ v) :
    l ≤ min u v := le_min hu hv

end SevenResiduePotential

#print axioms SevenResiduePotential.coefficientWeight_bounds
#print axioms SevenResiduePotential.coefficientWeight_step
#print axioms SevenResiduePotential.coefficient_tail_guard
#print axioms SevenResiduePotential.min_preserves_step
