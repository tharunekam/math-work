import Mathlib

namespace W28.QuantitativeRankGap

/-- Numerator and denominator of the product of the first n Euler factors,
    without reducing the fraction. -/
def numerator (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => numerator p n * (p n - 1)

def denominator (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => denominator p n * p n

def ratio (p : ℕ → ℕ) (n : ℕ) : ℝ :=
  (numerator p n : ℝ) / (denominator p n : ℝ)

private theorem den_pos {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) (n : ℕ) :
    0 < denominator p n := by
  induction n with
  | zero => simp [denominator]
  | succ i ih =>
    exact Nat.mul_pos ih (lt_of_lt_of_le (by decide : 0 < 2) (hp i))

private theorem ratio_le_one {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) (n : ℕ) :
    ratio p n ≤ 1 := by
  have h : numerator p n ≤ denominator p n := by
    induction n with
    | zero => simp [numerator, denominator]
    | succ i ih => exact Nat.mul_le_mul ih (Nat.sub_le _ _)
  exact (div_le_one (by exact_mod_cast den_pos hp n :
    (0 : ℝ) < denominator p n)).2 (by exact_mod_cast h)

private theorem ratio_step {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) (n : ℕ) :
    ratio p (n+1) = ratio p n - ratio p n / (p n : ℝ) := by
  have hp0 : (0 : ℝ) < p n := by exact_mod_cast (show 0 < p n by have := hp n; omega)
  have hd0 : (0 : ℝ) < denominator p n := by exact_mod_cast den_pos hp n
  have hp1 : 1 ≤ p n := le_trans (by decide : 1 ≤ 2) (hp n)
  simp only [ratio, numerator, denominator, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
  field_simp [ne_of_gt hp0, ne_of_gt hd0] <;> ring

private theorem tail_distance {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i)
    (hs : Monotone p) (j k : ℕ) :
    |ratio p j - ratio p (j+k)| ≤ (k : ℝ) / (p j : ℝ) := by
  have pj : (0 : ℝ) < p j := by exact_mod_cast (show 0 < p j by have := hp j; omega)
  induction k with
  | zero => simp
  | succ k ih =>
    have pt : (p j : ℝ) ≤ p (j+k) := by exact_mod_cast hs (show j ≤ j+k by omega)
    have hg : 0 ≤ ratio p (j+k) := by unfold ratio; positivity
    have step : |ratio p (j+k) / (p (j+k) : ℝ)| ≤ 1 / (p j : ℝ) := by
      rw [abs_of_nonneg (div_nonneg hg (le_trans pj.le pt))]
      exact (div_le_div_of_nonneg_right (ratio_le_one hp _) (le_trans pj.le pt)).trans
        (one_div_le_one_div_of_le pj pt)
    calc
      |ratio p j - ratio p (j + (k+1))| =
         |(ratio p j - ratio p (j+k)) + ratio p (j+k) / (p (j+k) : ℝ)| := by
           rw [Nat.add_succ, ratio_step hp]; congr 1 <;> ring
      _ ≤ |ratio p j - ratio p (j+k)| + |ratio p (j+k) / (p (j+k) : ℝ)| :=
        abs_add_le _ _
      _ ≤ (k : ℝ) / (p j : ℝ) + 1 / (p j : ℝ) := add_le_add ih step
      _ = ((k+1 : ℕ) : ℝ) / (p j : ℝ) := by push_cast; ring

private theorem prefix_gap {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) {a : ℤ} {b : ℕ}
    (hb : 0 < b) (i : ℕ)
    (hn : (b : ℤ) * numerator p i ≠ a * denominator p i) :
    1 ≤ |ratio p i - (a : ℝ) / b| * ((b : ℝ) * denominator p i) := by
  have hi : (1 : ℤ) ≤ |(b : ℤ)*numerator p i - a*denominator p i| := by
    have hz := sub_ne_zero.mpr hn
    rcases lt_or_gt_of_ne hz with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hreal : (1 : ℝ) ≤ |(b : ℝ)*numerator p i - (a : ℝ)*denominator p i| := by
    exact_mod_cast hi
  have db : (0 : ℝ) < denominator p i := by exact_mod_cast den_pos hp i
  have bp : (0 : ℝ) < b := by exact_mod_cast hb
  have eqn : (b : ℝ)*numerator p i - (a : ℝ)*denominator p i =
      (ratio p i - (a : ℝ)/b) * ((b : ℝ)*denominator p i) := by
    unfold ratio
    field_simp [ne_of_gt bp, ne_of_gt db] <;> ring
  rwa [eqn, abs_mul, abs_of_pos (mul_pos bp db)] at hreal

private def bound (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => c * bound c n * bound c n

private theorem bound_closed (c n : ℕ) : bound c n = c^(2^n-1) := by
  induction n with
  | zero => simp [bound]
  | succ n ih =>
    have hpos : 0 < 2^n := by positivity
    have he : 2^(n+1)-1 = (1+(2^n-1))+(2^n-1) := by rw [pow_succ]; omega
    rw [show Nat.succ n = n+1 by rfl, bound, ih, he, pow_add, pow_add, pow_one]

/-- Every sorted finite list of prime bases is covered: extend it constantly
    after the final entry. The proof in fact allows all integer bases ≥ 2,
    including repetitions. The numerator test includes the empty prefix. -/
theorem gap_of_nonzero_prefixes (p : ℕ → ℕ) (hp : ∀ i, 2 ≤ p i) (hs : Monotone p)
    (a : ℤ) (b r : ℕ) (hb : 0 < b) (hr : 0 < r)
    (hne : ∀ i ≤ r, (b : ℤ)*numerator p i ≠ a*denominator p i) :
    1 ≤ |ratio p r - (a : ℝ)/b| * ((2*b : ℕ) : ℝ) *
      (((2*b*r)^(2^r-1) : ℕ) : ℝ) := by
  let c := 2*b*r
  let delta := |ratio p r - (a : ℝ)/b|
  have hdelta : 0 ≤ delta := abs_nonneg _
  have bpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : 0 < c := by dsimp [c]; positivity
  have hB : Monotone (bound c) := by
    apply monotone_nat_of_le_succ
    intro n
    have z : 0 < bound c n := by rw [bound_closed]; positivity
    change bound c n ≤ c * bound c n * bound c n
    calc
      _ = 1 * bound c n * 1 := by simp
      _ ≤ c * bound c n * bound c n := Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) z
  suffices final : 1 ≤ delta * ((2*(b : ℝ))*bound c r) by
    simpa [delta, bound_closed, c, mul_assoc] using final
  by_contra! small
  have prefix : ∀ i, i ≤ r → denominator p i ≤ bound c i := by
    intro i
    induction i with
    | zero => simp [denominator, bound]
    | succ i ih =>
      intro hir
      have hir' : i ≤ r := by omega
      have hd := ih hir'
      have dr : denominator p i ≤ bound c r := hd.trans (hB hir')
      have dr' : (denominator p i : ℝ) ≤ bound c r := by exact_mod_cast dr
      let z := (b : ℝ) * denominator p i
      have hz : 0 ≤ z := by dsimp [z]; positivity
      have sm : delta * (2*z) < 1 := by
        apply lt_of_le_of_lt _ small
        apply mul_le_mul_of_nonneg_left _ hdelta
        dsimp [z]; nlinarith only [mul_le_mul_of_nonneg_left dr' bpos.le]
      have pn : p i ≤ c * denominator p i := by
        by_contra! too
        have big : ((2*(b : ℝ))*r)*denominator p i < (p i : ℝ) := by
          exact_mod_cast (show 2*b*r*denominator p i < p i from too)
        have pi0 : (0 : ℝ) < p i := by exact_mod_cast (show 0 < p i by have := hp i; omega)
        have tail := tail_distance hp hs i (r-i)
        rw [show i+(r-i)=r by omega] at tail
        have kr : ((r-i : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r i
        have tail' : |ratio p i-ratio p r| ≤ (r : ℝ)/(p i : ℝ) :=
          tail.trans (div_le_div_of_nonneg_right kr pi0.le)
        have short : |ratio p i-ratio p r|*(2*z)<1 := by
          apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right tail' (by positivity)) _
          rw [div_mul_eq_mul_div, div_lt_iff₀ pi0]
          dsimp [z]; nlinarith only [big]
        have triangle : |ratio p i-(a : ℝ)/b| ≤ |ratio p i-ratio p r|+delta := by
          simpa [delta] using (abs_sub_le (ratio p i) (ratio p r) ((a : ℝ)/b))
        have pg := prefix_gap hp hb i (hne i hir')
        change 1 ≤ |ratio p i-(a : ℝ)/b|*z at pg
        nlinarith only [pg, mul_le_mul_of_nonneg_right triangle hz, short, sm]
      change denominator p i * p i ≤ c * bound c i * bound c i
      calc
        _ ≤ denominator p i * (c*denominator p i) := Nat.mul_le_mul_left _ pn
        _ = c*denominator p i*denominator p i := by ring
        _ ≤ c*bound c i*bound c i := Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hd
  have dr : (denominator p r : ℝ) ≤ bound c r := by exact_mod_cast prefix r le_rfl
  have pg := prefix_gap hp hb r (hne r le_rfl)
  change 1 ≤ delta*((b : ℝ)*denominator p r) at pg
  have end_le : (b : ℝ)*denominator p r ≤ (2*(b : ℝ))*bound c r := by
    nlinarith only [mul_le_mul_of_nonneg_left dr bpos.le,
      mul_nonneg bpos.le (Nat.cast_nonneg (bound c r) : (0 : ℝ) ≤ bound c r)]
  exact (not_lt_of_ge (pg.trans (mul_le_mul_of_nonneg_left end_le hdelta))) small

end W28.QuantitativeRankGap
