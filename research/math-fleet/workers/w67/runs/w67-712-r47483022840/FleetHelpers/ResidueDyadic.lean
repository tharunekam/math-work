import FleetHelpers.ResidueCoverDensity
import Mathlib.Algebra.Order.Ring.Pow

namespace FleetHelpers.ResidueCover

open FleetHelpers.Erdos712

private theorem half_block (q : ℕ) (hq : 0 < q) :
    (((q : ℝ)-1)/(q : ℝ))^q ≤ 1/2 := by
  let Q : ℝ := q
  have pos : 0 < Q := by exact_mod_cast hq
  have one : 1 ≤ Q := by exact_mod_cast (show 1 ≤ q by omega)
  let z := (Q-1)/Q
  have nz : 0 ≤ z := div_nonneg (sub_nonneg.mpr one) pos.le
  have invpos : 0 ≤ 1/Q := by positivity
  have hb := one_add_mul_le_pow (a := 1/Q) (by linarith) q
  have cancel : Q*(1/Q) = 1 := by field_simp
  have growth : 2 ≤ (1+1/Q)^q := by
    change 1+Q*(1/Q) ≤ _ at hb
    rw [cancel] at hb
    linarith only [hb]
  have product : z*(1+1/Q) ≤ 1 := by
    dsimp only [z]
    field_simp [pos.ne']
    nlinarith
  have bounded := pow_le_pow_left₀ (mul_nonneg nz (by linarith : 0 ≤ 1+1/Q)) product q
  rw [mul_pow,one_pow] at bounded
  have bound : z^q*2 ≤ (1 : ℝ) := (mul_le_mul_of_nonneg_left growth (pow_nonneg nz _)).trans bounded
  change z^q ≤ 1/2
  linarith

/-- An explicit discrete logarithmic rate. At every uniformity at least
2s·2^s, every larger clique order has density at least 1-2/2^s. -/
theorem dyadic_rate (s : ℕ) {r k : ℕ} {d : ℝ} (enough : 2*s*2^s ≤ r)
    (hk : r < k) (hd : HasDensity k r d) : 1-2/(2 : ℝ)^s ≤ d := by
  let q : ℕ := 2^s
  have pos : 0 < q := by dsimp only [q]; positivity
  have cast : (q : ℝ) = (2 : ℝ)^s := by dsimp only [q]; norm_cast
  have realpos : (0 : ℝ) < q := by exact_mod_cast pos
  have realone : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  let z : ℝ := ((q : ℝ)-1)/(q : ℝ)
  have zn : 0 ≤ z := div_nonneg (sub_nonneg.mpr realone) realpos.le
  have zone : z ≤ 1 := (div_le_one realpos).mpr (by linarith)
  have qpower : z^r ≤ (1/(2 : ℝ))^(2*s) := calc
    _ ≤ z^(2*s*q) := pow_le_pow_of_le_one zn zone enough
    _ = (z^q)^(2*s) := by rw [← pow_mul, Nat.mul_comm q (2*s)]
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg zn _) (half_block q pos) _
  have invert : (q : ℝ)*(1/(2 : ℝ))^(2*s) = 1/(q : ℝ) := by
    rw [cast,show 2*s = s+s by omega,pow_add,one_div_pow]
    field_simp
  have err : (q : ℝ)*z^r ≤ 1/(q : ℝ) :=
    (mul_le_mul_of_nonneg_left qpower realpos.le).trans_eq invert
  have h := density_lower pos hk hd
  change 1-1/(q : ℝ)-(q : ℝ)*z^r ≤ d at h
  rw [← cast]
  linarith only [h,err]

#print axioms dyadic_rate
end FleetHelpers.ResidueCover
