prelude
import Init.Data.Nat.Lemmas
import Init.Omega

namespace OeisA67599Research

/-- At arity k+1 the first excluded exponent is 8(k+1).
This estimate uses the leading-prime decimal budget 15 * 100^k. -/
theorem arity_exponent_threshold (k : Nat) :
    (15 * 100 ^ k) * (8*k + 8) ≤ 2 ^ (8*k + 7) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlocal : 100 * (8*(k+1)+8) ≤ 256 * (8*k+8) := by omega
    calc
      (15 * 100 ^ (k+1)) * (8*(k+1)+8) =
          (15 * 100 ^ k) * (100 * (8*(k+1)+8)) := by
            rw [Nat.pow_succ 100 k, ← Nat.mul_assoc 15 (100^k) 100,
              Nat.mul_assoc (15*100^k) 100 _]
      _ ≤ (15 * 100 ^ k) * (256 * (8*k+8)) := Nat.mul_le_mul_left _ hlocal
      _ = ((15 * 100 ^ k) * (8*k+8)) * 256 := by
            rw [Nat.mul_comm 256 (8*k+8)]
            exact (Nat.mul_assoc _ _ _).symm
      _ ≤ 2^(8*k+7) * 256 := Nat.mul_le_mul_right _ ih
      _ = 2^(8*(k+1)+7) := by
            rw [show 8*(k+1)+7 = (8*k+7)+8 by omega]
            exact (Nat.pow_add 2 (8*k+7) 8).symm

/-- The exponential lower bound persists beyond any positive threshold. -/
theorem arity_exponential_tail (B a t : Nat) (ha : 0 < a)
    (h : B*a ≤ 2^(a-1)) : B*(a+t) ≤ 2^(a+t-1) := by
  induction t with
  | zero => simpa only [Nat.add_zero] using h
  | succ t ih =>
    have hstep : a+(t+1) ≤ (a+t)+(a+t) := by omega
    calc
      B*(a+(t+1)) ≤ B*((a+t)+(a+t)) := Nat.mul_le_mul_left _ hstep
      _ = (B*(a+t))*2 := by rw [Nat.mul_add]; omega
      _ ≤ 2^(a+t-1)*2 := Nat.mul_le_mul_right _ ih
      _ = 2^(a+(t+1)-1) := by
            rw [show a+(t+1)-1 = (a+t-1)+1 by omega, Nat.pow_succ]

/-- Any repeated prime p contributes at least p/2 to the total product
of p^(e-1)/e losses. -/
theorem repeated_prime_cost (p k : Nat) (hp : 2 ≤ p) :
    (k+2)*p ≤ 2*p^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have bound := Nat.mul_le_mul_right (k+2) hp
    have hs : k+1+2 ≤ p*(k+2) := by omega
    calc
      (k+1+2)*p ≤ (p*(k+2))*p := Nat.mul_le_mul_right p hs
      _ = p*((k+2)*p) := Nat.mul_assoc _ _ _
      _ ≤ p*(2*p^(k+1)) := Nat.mul_le_mul_left p ih
      _ = 2*p^(k+1+1) := by
            rw [Nat.pow_succ p (k+1), Nat.mul_comm p (2*p^(k+1)),
              Nat.mul_assoc 2 (p^(k+1)) p]

end OeisA67599Research
