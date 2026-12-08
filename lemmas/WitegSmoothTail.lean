import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact bounds for the three finite rectangular strips that cover the omitted
smooth terminal exponents in Witeg's abundance search. An index of zero in
the binary dimension represents exponent one in p + 1. -/
namespace WitegSmoothTail

/-- 1 + r + ... + r^(n-1), with the empty sum at n = 0. -/
def geom (r : ℚ) : Nat → ℚ
  | 0 => 0
  | n + 1 => geom r n + r ^ n

theorem geom_nonneg {r : ℚ} (hr : 0 ≤ r) (n : Nat) : 0 ≤ geom r n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (pow_nonneg hr n)

theorem geom_complement (r : ℚ) (n : Nat) : (1-r) * geom r n = 1-r^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom, mul_add, ih, pow_succ]; ring

theorem geom_le {r : ℚ} (hr : 0 ≤ r) (hlt : r < 1) (n : Nat) :
    geom r n ≤ 1 / (1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hlt)).2
  rw [mul_comm, geom_complement]
  linarith [pow_nonneg hr n]

private theorem shifted_le {r : ℚ} (hr : 0 ≤ r) (hlt : r < 1) (start n : Nat) :
    r^start * geom r n ≤ 1/(1-r) - geom r start := by
  have hu := mul_le_mul_of_nonneg_left (geom_le hr hlt n) (pow_nonneg hr start)
  have heq : r^start * (1/(1-r)) = 1/(1-r) - geom r start := by
    have hne : 1-r ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    field_simp [hne]
    linarith [geom_complement r start]
  exact hu.trans heq.le

/-- Bound a rectangular cover of all three omitted regions. The three terms
represent j ≥ 1, j = 0 with i ≥ I+1, and j = 0 with i ≤ I and k > K.
The six lengths are arbitrary finite extents in the unbounded directions. -/
theorem omitted_boxes_le {r s : ℚ} (hr : 0 ≤ r) (hr1 : r < 1) (hs : 0 ≤ s) (hs1 : s < 1)
    (I K a b c d e f : Nat) :
    geom (1/2) a * geom r b * (s * geom s c)
      + geom (1/2) d * (r^(I+1) * geom r e)
      + ((1/2 : ℚ)^K * geom (1/2) f) * geom r (I+1) ≤
    2 * (1/(1-r)) * (s/(1-s))
      + 2 * (1/(1-r) - geom r (I+1))
      + 2 * (1/2 : ℚ)^K * geom r (I+1) := by
  have half (n : Nat) : geom (1/2) n ≤ 2 := by
    convert geom_le (r := (1/2 : ℚ)) (by norm_num) (by norm_num) n using 1
    norm_num
  have invNonneg : 0 ≤ 1 / (1 - r) := div_nonneg zero_le_one (sub_nonneg.mpr hr1.le)
  have a0 := geom_nonneg hr b
  have j0 := mul_nonneg hs (geom_nonneg hs c)
  have hsb : s * geom s c ≤ s/(1-s) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (geom_le hs hs1 c) hs
  have first := mul_le_mul (mul_le_mul (half a) (geom_le hr hr1 b) a0 (by norm_num : (0:ℚ)≤2))
    hsb j0 (mul_nonneg (by norm_num : (0:ℚ)≤2) invNonneg)
  have hi0 := mul_nonneg (pow_nonneg hr (I+1)) (geom_nonneg hr e)
  have second := mul_le_mul (half d) (shifted_le hr hr1 (I+1) e) hi0 (by norm_num : (0:ℚ)≤2)
  have third := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (half f) (by positivity : (0:ℚ) ≤ (1/2 : ℚ)^K))
    (geom_nonneg hr (I+1))
  have final := add_le_add (add_le_add first second) third
  simpa only [mul_comm ((1/2 : ℚ)^K) 2] using final

/-- For a terminal with j=1, i=0 and z congruent to 2 modulo 3,
odd binary exponents would give a multiple of 3. Only odd binary *indices*
k-1 remain. Their geometric sum is at most 2/3, compared with 2 in the
unrestricted strip. This bound includes all i≥1 or j≥2 without any parity filter. -/
theorem residue_large_base_le {r s : ℚ} (hr : 0 ≤ r) (hr1 : r < 1) (hs : 0 ≤ s) (hs1 : s < 1)
    (a b c d e f : Nat) :
    (1/2 : ℚ) * geom (1/4) a * s
    + geom (1/2) b * (r * geom r c) * (s * geom s d)
    + geom (1/2) e * (s^2 * geom s f)
    ≤ 2 * (1/(1-r)) * (s/(1-s)) - 4*s/3 := by
  have hhalf (n : Nat) : geom (1/2) n ≤ 2 := by
    convert geom_le (r := (1/2 : ℚ)) (by norm_num) (by norm_num) n using 1
    norm_num
  have hquart : geom (1/4) a ≤ 4/3 := by
    convert geom_le (r := (1/4 : ℚ)) (by norm_num) (by norm_num) a using 1
    norm_num
  have single := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hquart (by norm_num : (0:ℚ)≤1/2)) hs
  have invNonneg : 0 ≤ 1 / (1 - r) := div_nonneg zero_le_one (sub_nonneg.mpr hr1.le)
  have rg := mul_le_mul_of_nonneg_left (geom_le hr hr1 c) hr
  have sg := mul_le_mul_of_nonneg_left (geom_le hs hs1 d) hs
  have rows := mul_le_mul (mul_le_mul (hhalf b) rg (mul_nonneg hr (geom_nonneg hr c))
    (by norm_num : (0:ℚ)≤2)) sg (mul_nonneg hs (geom_nonneg hs d))
    (mul_nonneg (by norm_num) (mul_nonneg hr invNonneg))
  have cols := mul_le_mul (hhalf e)
    (mul_le_mul_of_nonneg_left (geom_le hs hs1 f) (sq_nonneg s))
    (mul_nonneg (sq_nonneg _) (geom_nonneg hs _)) (by norm_num : (0:ℚ)≤2)
  apply (add_le_add (add_le_add single rows) cols).trans_eq
  field_simp [ne_of_gt (sub_pos.mpr hr1), ne_of_gt (sub_pos.mpr hs1)]
  ring

/-- The reciprocal of an increasing positive base decreases. In particular,
the formal tail may use a uniform lower bound Z in place of the actual z. -/
theorem reciprocal_rate {Z z : ℚ} (hZ : 1 < Z) (hz : Z ≤ z) :
    0 ≤ 1/z ∧ 1/z ≤ 1/Z ∧ 1/Z < 1 := by
  have pZ : 0 < Z := by linarith
  have pz : 0 < z := pZ.trans_le hz
  exact ⟨by positivity, (div_le_div_iff₀ pz pZ).2 (by linarith), (div_lt_iff₀ pZ).2 (by linarith)⟩

#print axioms WitegSmoothTail.omitted_boxes_le
#print axioms WitegSmoothTail.residue_large_base_le
#print axioms WitegSmoothTail.reciprocal_rate

end WitegSmoothTail
