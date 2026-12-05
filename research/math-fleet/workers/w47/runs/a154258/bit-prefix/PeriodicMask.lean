module

prelude
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Omega
import Init.ByCases
import Init.Data.Int.Pow
import Init.RCases

@[expose] public section

namespace A154258.PrimeMask

/-- The low 2^k periods of the indicator for multiples of q. -/
def mask (q : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let lower := mask q k
    lower ||| (lower <<< (q * 2^k))

/-- A bit is set exactly when its index is a multiple within the constructed prefix. -/
theorem testBit_mask (q : Nat) (hq : 0 < q) (k p : Nat) :
    (mask q k).testBit p = true ↔ q ∣ p ∧ p < q * 2^k := by
  induction k generalizing p with
  | zero =>
    rw [mask, Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.pow_zero, Nat.mul_one]
    constructor
    · intro h
      subst p
      exact ⟨Nat.dvd_zero _, hq⟩
    · rintro ⟨hd, hlt⟩
      cases p with
      | zero => rfl
      | succ p =>
        have := Nat.le_of_dvd (Nat.succ_pos p) hd
        omega
  | succ k ih =>
    have step : q * 2^(k+1) = q * 2^k + q * 2^k := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, step]
    by_cases h : q * 2^k ≤ p
    · rw [Nat.dvd_sub_iff_left h (Nat.dvd_mul_right q (2^k))]
      omega
    · omega

theorem testBit_mask_of_lt {q k p : Nat} (hq : 0 < q) (hp : p < q * 2^k) :
    (mask q k).testBit p = true ↔ q ∣ p := by
  rw [testBit_mask q hq]
  simp only [hp, and_true]

theorem testBit_mask_of_le {q k p : Nat} (hq : 0 < q) (hp : q * 2^k ≤ p) :
    (mask q k).testBit p = false := by
  cases h : (mask q k).testBit p with
  | false => rfl
  | true =>
    have hlt := ((testBit_mask q hq k p).mp h).2
    omega

end A154258.PrimeMask

#print axioms A154258.PrimeMask.testBit_mask
#print axioms A154258.PrimeMask.testBit_mask_of_lt
#print axioms A154258.PrimeMask.testBit_mask_of_le
