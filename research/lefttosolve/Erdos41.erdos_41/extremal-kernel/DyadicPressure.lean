module
prelude
public import Init

@[expose] public section
namespace Erdos41.DyadicPressure

def goodCount (good : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => goodCount good n + if good n then 1 else 0

/-- A one-sided per-step doubling bound on the ordinary scales and a
larger bound on exceptional scales give this exact multiplicative budget. -/
theorem budget (f : Nat → Nat) (good : Nat → Bool) (M n : Nat)
    (ordinary : ∀ i, good i=false → f (i+1) ≤ 2*f i)
    (large : ∀ i, good i=true → f (i+1) ≤ 2*M*f i) :
    f n ≤ 2^n * M^(goodCount good n) * f 0 := by
  induction n with
  | zero => simp [goodCount]
  | succ n ih =>
    cases test : good n with
    | false =>
      calc
        f (n+1) ≤ 2*f n := ordinary n test
        _ ≤ 2*(2^n*M^(goodCount good n)*f 0) := Nat.mul_le_mul_left _ ih
        _ = _ := by simp [goodCount,test,Nat.pow_succ] <;> ac_rfl
    | true =>
      calc
        f (n+1) ≤ 2*M*f n := large n test
        _ ≤ 2*M*(2^n*M^(goodCount good n)*f 0) := Nat.mul_le_mul_left _ ih
        _ = _ := by simp [goodCount,test,Nat.pow_succ] <;> ac_rfl

/-- Cubic growth across dyadic ranks forces a quantitative lower bound on
the number of scales at which the next value doubles. -/
theorem pressure (f : Nat → Nat) (good : Nat → Bool) (C M n : Nat)
    (start : 0<f 0) (growth : 8^n*f 0 ≤ C*f n)
    (ordinary : ∀ i, good i=false → f (i+1) ≤ 2*f i)
    (large : ∀ i, good i=true → f (i+1) ≤ 2*M*f i) :
    4^n ≤ C * M^(goodCount good n) := by
  have b := budget f good M n ordinary large
  have scaled : (2^n*f 0)*4^n ≤ (2^n*f 0)*(C*M^(goodCount good n)) := by
    calc
      (2^n*f 0)*4^n = 8^n*f 0 := by
        rw [show (8:Nat)=2*4 from rfl,Nat.mul_pow]
        ac_rfl
      _ ≤ C*f n := growth
      _ ≤ C*(2^n*M^(goodCount good n)*f 0) := Nat.mul_le_mul_left _ b
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos (Nat.pow_pos (by decide)) start)

end Erdos41.DyadicPressure
#print axioms Erdos41.DyadicPressure.pressure
