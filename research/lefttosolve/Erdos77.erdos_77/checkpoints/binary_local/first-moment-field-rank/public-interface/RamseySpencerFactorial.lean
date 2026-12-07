module
prelude
public import RamseyFactorialCubic
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

private theorem polynomial_step (n : Nat) (hn : 128≤n) : 121*(n+1)^4≤128*n^4 := by
  have h : 128*(n+1)≤129*n := by omega
  have cert : 121*129^4≤128*128^4 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left (c:=128^4)
  · calc
      _ = 121*(128*(n+1))^4 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ 121*(129*n)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)
      _ = (121*129^4)*n^4 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (128*128^4)*n^4 := Nat.mul_le_mul_right _ cert
      _ = _ := by ac_rfl
  · decide

private theorem entropy_step (n : Nat) (hn : 128≤n) :
    (n+1)^4*((n+1)^n)^2≤8*(n^4*(n^n)^2) := by
  have h := Nat.pow_le_pow_left (one_plus_reciprocal n) 2
  have hs : 16*((n+1)^n)^2≤121*(n^n)^2 := by
    simpa only [Nat.mul_pow, show 4^2=16 from rfl, show 11^2=121 from rfl] using h
  have hp := polynomial_step n hn
  apply Nat.le_of_mul_le_mul_left (c:=16)
  · calc
      _ = (n+1)^4*(16*((n+1)^n)^2) := by ac_rfl
      _ ≤ (n+1)^4*(121*(n^n)^2) := Nat.mul_le_mul_left _ hs
      _ = (121*(n+1)^4)*(n^n)^2 := by ac_rfl
      _ ≤ (128*n^4)*(n^n)^2 := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [show 128=16*8 from rfl]; ac_rfl
  · decide

/-- Squared factorial budget for the Lovász local lemma at an even Ramsey
order. The base case at 248 is checked by reduction with the Lean kernel. -/
theorem spencer_factorial_gap (k : Nat) (hk : 248≤k) :
    144*k^4*(k^k)^2 ≤ 8^k*(factorial k)^2 := by
  let p := fun n : Nat => 144*n^4*(n^n)^2≤8^n*(factorial n)^2
  have base : p 248 := by decide +kernel
  have advance (n : Nat) (hn : 248≤n) (ih : p n) : p (n+1) := by
    change 144*(n+1)^4*((n+1)^(n+1))^2 ≤ 8^(n+1)*(factorial (n+1))^2
    change 144*n^4*(n^n)^2≤8^n*(factorial n)^2 at ih
    calc
      _ = (144*((n+1)^4*((n+1)^n)^2))*(n+1)^2 := by
        rw [Nat.pow_succ (n+1) n, Nat.mul_pow]; ac_rfl
      _ ≤ (144*(8*(n^4*(n^n)^2)))*(n+1)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (entropy_step n (by omega)))
      _ = (8*(144*n^4*(n^n)^2))*(n+1)^2 := by ac_rfl
      _ ≤ (8*(8^n*(factorial n)^2))*(n+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = _ := by rw [Nat.pow_succ 8, factorial, Nat.mul_pow]; ac_rfl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => exact base
  | succ j ih => exact advance (248+j) (by omega) (ih (by omega))

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.spencer_factorial_gap
