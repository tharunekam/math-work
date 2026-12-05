import FormalConjecturesUtil
import Init.Data.Nat.Bitwise.Lemmas

/-! A logarithmic-depth bit mask for the low bit of each base-2^w digit. -/

namespace W96PackedMask

/-- The low bits of the first 2^k digits of width w. -/
def mask (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let p := mask w k; p ||| (p <<< (w*2^k))

theorem zero_off_grid {w : ℕ} (k i : ℕ) (off : i%w ≠ 0) :
    (mask w k).testBit i = false := by
  induction k generalizing i with
  | zero =>
    change (1 : ℕ).testBit i = false
    cases h : (1 : ℕ).testBit i with
    | false => rfl
    | true =>
      have hi := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
      subst i
      simp at off
  | succ k ih =>
    rw [mask, Nat.testBit_or, ih i off, Bool.false_or, Nat.testBit_shiftLeft]
    by_cases h : w*2^k ≤ i
    · have rest : (i-w*2^k)%w ≠ 0 := by
        intro hr
        apply off
        calc
          i%w = ((i-w*2^k)+w*2^k)%w := congrArg (fun n => n%w) (Nat.sub_add_cancel h).symm
          _ = 0 := by simp [Nat.add_mod,hr]
      simp [h, ih _ rest]
    · simp [h]

/-- If masking leaves a nonnegative integer unchanged, each base-2^w digit
has value at most one. Only off-grid bits are used in this implication. -/
theorem digit_le_one {x w k : ℕ} (ok : x &&& mask w k = x) (i : ℕ) :
    ((x >>> (w*i)) % 2^w) ≤ 1 := by
  let digit := (x >>> (w*i)) % 2^w
  have high : digit >>> 1 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight, Nat.zero_testBit]
    change (((x >>> (w*i)) % 2^w).testBit (1+j)) = false
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases h : 1+j < w
    · have mod : (w*i+(1+j))%w = 1+j := by simp [Nat.add_mod,Nat.mod_eq_of_lt h]
      have off : (w*i+(1+j))%w ≠ 0 := by rw [mod]; omega
      have zero := zero_off_grid k (w*i+(1+j)) off
      have eqn := congrArg (fun v : ℕ => v.testBit (w*i+(1+j))) ok
      simp only [Nat.testBit_and,zero,Bool.and_false] at eqn
      simp only [h,decide_true,Bool.true_and,← eqn]
    · simp [h]
  rw [Nat.shiftRight_eq_div_pow] at high
  change digit/2 = 0 at high
  change digit ≤ 1
  omega

/-- Read digits after a common leading offset, in the arithmetic form used by
a no-carry convolution identity. -/
theorem offset_digit_le_one {z w k offset : ℕ}
    (ok : (z >>> (w*offset)) &&& mask w k = (z >>> (w*offset))) (d : ℕ) :
    z / (2^w)^(offset+d) % (2^w) ≤ 1 := by
  have h := digit_le_one ok d
  simpa only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    ← Nat.pow_add,← Nat.mul_add,Nat.pow_mul] using h

end W96PackedMask
