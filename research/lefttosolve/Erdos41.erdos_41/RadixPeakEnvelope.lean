import Init
import Lean.Elab.Tactic.Omega

namespace Erdos41.RadixPeakEnvelope

theorem suffix_capacity (p k : Nat) (radices : List Nat)
    (cap : ∀ b ∈ radices, b^k ≤ p^(k+1)) :
    radices.prod^k ≤ p^((k+1)*radices.length) := by
  induction radices with
  | nil => simp
  | cons b tail ih =>
    have left := cap b (by simp)
    have right := ih (fun n hn => cap n (List.mem_cons_of_mem _ hn))
    simpa only [List.prod_cons, List.length_cons, Nat.mul_pow, Nat.mul_succ, Nat.pow_add,
      Nat.mul_comm (p ^ ((k+1) * tail.length))] using Nat.mul_le_mul left right

theorem partial_digit (p u k : Nat) : (min p u)^(k+1) ≤ p*u^k := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.min_le_left ..) (Nat.pow_le_pow_left (Nat.min_le_right ..) _)

theorem digit_capacity (p b C k : Nat) (h : b≤C*p) :
    p*b^k ≤ C^k*p^(k+1) := by
  calc
    p*b^k ≤ p*(C*p)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = C^k*p^(k+1) := by rw [Nat.mul_pow, Nat.pow_succ]; ac_rfl

/-- An upper bound for a partially occupied radix digit implies the full-block peak ceiling. -/
theorem finite_envelope (p k C A L u n X b : Nat) (low tail : List Nat)
    (capacity : n^k ≤ A*p^low.length*min p u)
    (window : L*low.prod*u ≤ X) (current : b ≤ C*p)
    (more : ∀ d ∈ tail, d^k ≤ p^(k+1)) :
    n^(k*(k+1))*L^k*(low.prod*b*tail.prod)^k ≤
      A^(k+1)*C^k*p^((k+1)*(low.length+1+tail.length))*X^k := by
  have h₁ := Nat.pow_le_pow_left capacity (k+1)
  have h₂ := partial_digit p u k
  have h₃ := digit_capacity p b C k current
  have h₄ := suffix_capacity p k tail more
  have h₅ := Nat.pow_le_pow_left window k
  calc
    n^(k*(k+1))*L^k*(low.prod*b*tail.prod)^k
        ≤ (A*p^low.length*min p u)^(k+1)*L^k*(low.prod*b*tail.prod)^k := by
          rw [Nat.pow_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
    _ = A^(k+1)*(p^low.length)^(k+1)*((min p u)^(k+1))*(L^k*low.prod^k*b^k*tail.prod^k) := by
          simp only [Nat.mul_pow]; ac_rfl
    _ ≤ A^(k+1)*(p^low.length)^(k+1)*(p*u^k)*(L^k*low.prod^k*b^k*tail.prod^k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)
    _ = (A^(k+1)*(p^low.length)^(k+1))*(p*b^k)*tail.prod^k*(L*low.prod*u)^k := by
          simp only [Nat.mul_pow]; ac_rfl
    _ ≤ (A^(k+1)*(p^low.length)^(k+1))*(C^k*p^(k+1))*p^((k+1)*tail.length)*X^k :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃) h₄) h₅
    _ = A^(k+1)*C^k*p^((k+1)*(low.length+1+tail.length))*X^k := by
          have hp : p^((k+1)*(low.length+1+tail.length)) =
              (p^low.length)^(k+1) * p^(k+1) * p^((k+1)*tail.length) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one,
              Nat.pow_add p ((k+1)*low.length+(k+1)) ((k+1)*tail.length),
              Nat.pow_add p ((k+1)*low.length) (k+1),
              Nat.mul_comm (k+1) low.length, Nat.pow_mul]
          rw [hp]
          ac_rfl

#print axioms Erdos41.RadixPeakEnvelope.suffix_capacity
#print axioms Erdos41.RadixPeakEnvelope.finite_envelope

end Erdos41.RadixPeakEnvelope
