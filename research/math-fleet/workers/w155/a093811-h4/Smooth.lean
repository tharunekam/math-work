prelude
import Init.Omega
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Lemmas
import Init.Data.List.Range
import Init.Data.List.Basic
import Init.Data.List.Nat.Sum

namespace A093811.SmallCofactor.Smooth

/-- Decimal digit product after at most sixteen divisions, with the empty product convention. -/
def digitP : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n = 0 then 1 else n % 10 * digitP fuel (n / 10)

/-- A width-sixteen leading string of nines fixes this entire prefix of the quotient. -/
def cap (q : Nat) := digitP 16 ((10^16 - 1) / q)

def term (a b : Nat) : Nat :=
  let q := 2^a * 5^b
  if q < 10^9 then cap q else 0

def pureTwo (first : Nat) : Nat :=
  ((List.range 30).map fun a => if first ≤ a then term a 0 else 0).sum

def pureFive : Nat :=
  ((List.range 12).map fun a => term 0 (a+1)).sum

def mixed : Nat :=
  ((List.range 29).map fun a => ((List.range 12).map fun b => term (a+1) (b+1)).sum).sum

set_option maxRecDepth 65536 in
theorem prefix_table : 9^16 = 1853020188851841 ∧ cap 1 = 9^16 ∧ 9 * cap 2 = 4 * 9^16 ∧
    pureTwo 2 = 218724754834368 ∧ pureTwo 5 = 1818870816960 ∧
    pureFive = 293891223376026 ∧ mixed = 398650074751316 := by decide +kernel

/-- An actual digit-product recurrence agrees with the executable finite-width product. -/
theorem digitP_eq (w : Nat → Nat) (w0 : w 0 = 1)
    (step : ∀ n, 0 < n → w n = n % 10 * w (n/10)) (a n : Nat) (hn : n < 10^a) :
    digitP a n = w n := by
  induction a generalizing n with
  | zero =>
    have eq : n = 0 := by simpa using hn
    rw [eq,w0]
    rfl
  | succ a ih =>
    by_cases h : n = 0
    · simp [digitP,h,w0]
    · have hl : n / 10 < 10^a := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using hn)
      rw [digitP,if_neg h,ih (n/10) hl,←step n (Nat.pos_of_ne_zero h)]

theorem cap_eq (w : Nat → Nat) (w0 : w 0 = 1)
    (step : ∀ n, 0 < n → w n = n % 10 * w (n/10)) (q : Nat) :
    cap q = w ((10^16 - 1) / q) := by
  apply digitP_eq w w0 step
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)

theorem exponent_bounds (a b : Nat) (h : 2^a * 5^b < 10^9) : a < 30 ∧ b < 13 := by
  have h2 : 2^a ≤ 2^a * 5^b := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^a) (Nat.one_le_pow b 5 (by decide))
  have h5 : 5^b ≤ 2^a * 5^b := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (5^b) (Nat.one_le_pow a 2 (by decide))
  constructor
  · apply Nat.lt_of_not_ge
    intro bad
    have contra := Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<2) bad) h2
    exact (show ¬ 2^30 < 10^9 by decide) (Nat.lt_of_le_of_lt contra h)
  · apply Nat.lt_of_not_ge
    intro bad
    have contra := Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<5) bad) h5
    exact (show ¬ 5^13 < 10^9 by decide) (Nat.lt_of_le_of_lt contra h)

/-- The quotient prefix is independent of the discarded decimal suffix. -/
theorem quotient_prefix (n q t H : Nat) (hn : n / 10^t = H) :
    (n/q)/10^t = H/q := by
  rw [←hn, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm q]

theorem cofactor_cap (w : Nat → Nat) (w0 : w 0 = 1)
    (step : ∀ n, 0 < n → w n = n % 10 * w (n/10))
    (weight_bound : ∀ t n, w n ≤ 9^t * w (n/10^t)) (n q t : Nat)
    (hn : n/10^t = 10^16-1) : w (n/q) ≤ 9^t * cap q := by
  simpa only [quotient_prefix n q t _ hn, cap_eq w w0 step] using weight_bound t (n/q)

end A093811.SmallCofactor.Smooth
