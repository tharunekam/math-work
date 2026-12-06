import Mathlib

/-! A five-stage population count for a bounded word, for the A247824
middle-sieve certificates. Every stage adds adjacent base-two fields.
The computational masks are geometric quotients. -/

namespace W844.PackedCount

def mask (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ w - 1) + 2 ^ (w + w) * mask w n

theorem mask_product (w n : ℕ) :
    mask w n * (2 ^ w + 1) + 1 = (2 ^ (w + w)) ^ n := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    have h : 1 ≤ 2 ^ w := Nat.two_pow_pos _
    have hd : (2 ^ w - 1) + 1 = 2 ^ w := Nat.sub_add_cancel h
    rw [mask, pow_succ, ← ih, pow_add]
    generalize 2 ^ w - 1 = d at hd ⊢
    rw [← hd]
    ring

theorem quotient_mask (w n : ℕ) :
    ((2 ^ (w + w)) ^ n - 1) / (2 ^ w + 1) = mask w n := by
  rw [← mask_product, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by positivity)]

def low (w n z : ℕ) := z &&& mask w n
def pair (w n z : ℕ) := low w n z + low w n (z / 2 ^ w)

theorem low_split (w n z : ℕ) :
    low w (n+1) z = z % 2 ^ w + 2 ^ (w+w) * low w n (z / 2 ^ (w+w)) := by
  let B : ℕ := 2 ^ w
  let C : ℕ := 2 ^ (w+w)
  have hb : 0 < B := Nat.two_pow_pos _
  have hc : 0 < C := Nat.two_pow_pos _
  have hm : B ≤ C := Nat.pow_le_pow_right (by decide) (by omega)
  have ht : B-1 < C := by omega
  have hd : B ∣ C := ⟨B, by dsimp [C,B]; rw [pow_add]⟩
  have hm0 : mask w (n+1) % C = B - 1 := by
    change (B - 1 + C * mask w n) % C = B - 1
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hm1 : mask w (n+1) / C = mask w n := by
    change (B - 1 + C * mask w n) / C = mask w n
    rw [Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt ht, Nat.zero_add]
  have bot : low w (n+1) z % C = z % B := by
    change (z &&& mask w (n+1)) % 2 ^ (w+w) = z % B
    rw [Nat.and_mod_two_pow, hm0, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ hd]
  have top : low w (n+1) z / C = low w n (z/C) := by
    change (z &&& mask w (n+1)) / 2 ^ (w+w) = (z/C) &&& mask w n
    rw [Nat.and_div_two_pow, hm1]
  exact (Nat.mod_add_div (low w (n+1) z) C).symm.trans (by rw [bot,top])

def fieldSum (w z : ℕ) := z % 2^w + (z / 2^w) % 2^w

theorem pair_split (w n z : ℕ) :
    pair w (n+1) z = fieldSum w z + 2^(w+w) * pair w n (z / 2^(w+w)) := by
  have hc : z / 2^w / 2^(w+w) = z / 2^(w+w) / 2^w := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul, Nat.mul_comm (2^w)]
  simp only [pair, low_split, hc, fieldSum]
  ring

theorem fieldSum_lt {w : ℕ} (hw : 0 < w) (z : ℕ) : fieldSum w z < 2^(w+w) := by
  have hb : 2 ≤ 2^w := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  have h₁ := Nat.mod_lt z (Nat.two_pow_pos w)
  have h₂ := Nat.mod_lt (z / 2^w) (Nat.two_pow_pos w)
  unfold fieldSum
  rw [pow_add]
  calc
    _ < 2 * 2^w := by omega
    _ ≤ 2^w * 2^w := Nat.mul_le_mul_right _ hb

theorem pair_bound {w : ℕ} (hw : 0 < w) (n z : ℕ) : pair w n z < (2^(w+w))^n := by
  induction n generalizing z with
  | zero => simp [pair,low,mask]
  | succ n ih =>
    rw [pair_split]
    calc
      _ < 2^(w+w) + 2^(w+w) * pair w n (z / 2^(w+w)) :=
        Nat.add_lt_add_right (fieldSum_lt hw z) _
      _ = 2^(w+w) * (pair w n (z / 2^(w+w)) + 1) := by ring
      _ ≤ 2^(w+w) * (2^(w+w))^n := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by rw [pow_succ]; ring

def digitSum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, z => z % (2^w) + digitSum w n (z / 2^w)

theorem pair_digits {w : ℕ} (hw : 0 < w) (n z : ℕ) :
    digitSum (w+w) n (pair w n z) = digitSum w (2*n) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have ht := fieldSum_lt hw z
    have hpow : 2^w * 2^w = 2^(w+w) := (pow_add _ _ _).symm
    rw [show 2*(n+1) = 2*n+2 by omega]
    change pair w (n+1) z % 2^(w+w) + digitSum (w+w) n (pair w (n+1) z / 2^(w+w)) =
      z % 2^w + ((z/2^w) % 2^w + digitSum w (2*n) (z/2^w/2^w))
    rw [pair_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, Nat.zero_add,
        ih, Nat.div_div_eq_div_mul, hpow]
    simp only [fieldSum, Nat.add_assoc]

theorem digits_mod {w : ℕ} (hw : 0 < w) (n z : ℕ) (hz : z < (2^w)^n) :
    z ≡ digitSum w n z [MOD 2^w-1] := by
  have hb : 0 < 2^w := Nat.two_pow_pos _
  have hmod : 2^w ≡ 1 [MOD 2^w-1] := by
    change 2^w % (2^w-1) = 1 % (2^w-1)
    nth_rw 1 [show 2^w = (2^w-1) + 1 by omega]
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  induction n generalizing z with
  | zero => have : z = 0 := by simpa using hz
            subst z; rfl
  | succ n ih =>
    have hq : z / 2^w < (2^w)^n := (Nat.div_lt_iff_lt_mul hb).2 (by simpa [pow_succ] using hz)
    have h := (Nat.ModEq.refl (z % 2^w)).add (hmod.mul (ih _ hq))
    simpa only [Nat.mod_add_div, Nat.one_mul, digitSum] using h

theorem bit_sum (n z : ℕ) :
    digitSum 1 n z = ∑ i ∈ Finset.range n, (z.testBit i).toNat := by
  induction n generalizing z with
  | zero => simp [digitSum]
  | succ n ih =>
    rw [digitSum, Finset.sum_range_succ', pow_one, ih]
    simp only [Nat.testBit_succ, Nat.toNat_testBit z 0, pow_zero, Nat.div_one]
    omega

def fastPair (w n z : ℕ) : ℕ :=
  let lo := ((2^(w+w))^n-1) / (2^w+1)
  (z &&& lo) + ((z / 2^w) &&& lo)

theorem fastPair_eq (w n z : ℕ) : fastPair w n z = pair w n z := by
  simp only [fastPair, quotient_mask, pair, low]

def packed32 (k z : ℕ) : ℕ :=
  fastPair 16 k (fastPair 8 (2*k) (fastPair 4 (4*k) (fastPair 2 (8*k) (fastPair 1 (16*k) z))))

def count (k z : ℕ) : ℕ := packed32 k z % 4294967295

theorem packed_digits (k z : ℕ) :
    digitSum 32 k (packed32 k z) = digitSum 1 (32*k) z := by
  simp only [packed32,fastPair_eq]
  rw [pair_digits (w := 16) (by decide), pair_digits (w := 8) (by decide),
    show 2*(2*k) = 4*k by omega, pair_digits (w := 4) (by decide),
    show 2*(4*k) = 8*k by omega, pair_digits (w := 2) (by decide),
    show 2*(8*k) = 16*k by omega, pair_digits (w := 1) (by decide),
    show 2*(16*k) = 32*k by omega]

theorem count_eq (k z : ℕ) (size : 32*k < 4294967295) :
    count k z = ∑ i ∈ Finset.range (32*k), (z.testBit i).toNat := by
  let r := fastPair 8 (2*k) (fastPair 4 (4*k) (fastPair 2 (8*k) (fastPair 1 (16*k) z)))
  have hr : packed32 k z < (2^32)^k := by
    change fastPair 16 k r < _
    rw [fastPair_eq]
    exact pair_bound (w := 16) (by decide) k r
  have h := digits_mod (w := 32) (by decide) k (packed32 k z) hr
  rw [packed_digits, bit_sum] at h
  have bound : (∑ i ∈ Finset.range (32*k), (z.testBit i).toNat) ≤ 32*k := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (32*k), 1 :=
        Finset.sum_le_sum fun i _ => by cases z.testBit i <;> decide
      _ = _ := by simp
  change packed32 k z % 4294967295 = _
  exact Eq.trans h (Nat.mod_eq_of_lt (bound.trans_lt size))

example : count 1 4294967295 = 32 := by decide +kernel
example : count 2 18446744073709551615 = 64 := by decide +kernel

end W844.PackedCount
