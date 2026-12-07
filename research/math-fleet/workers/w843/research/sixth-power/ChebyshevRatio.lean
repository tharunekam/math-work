import ChebyshevStep

namespace Fleet687.ChebyshevStep

open Finset

theorem choose_weight (n k a : ℕ) (hk : k ≤ n) : n.choose k*a^k ≤ (a+1)^n := by
  let f := fun i : ℕ => a^i * 1^(n-i) * n.choose i
  have term : f k ≤ ∑ i ∈ range (n+1), f i :=
    single_le_sum (f:=f) (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega))
  calc
    _ = f k := by simp [f,Nat.mul_comm]
    _ ≤ ∑ i ∈ range (n+1), f i := term
    _ = _ := (add_pow a 1 n).symm

theorem power_le_choose {a k n : ℕ} (positive : 1 ≤ a) (size : a*k ≤ n) :
    a^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => rw [Nat.mul_succ] at size; omega
    | succ n =>
      have top : a*k+a ≤ n+1 := by simpa only [Nat.mul_succ] using size
      have earlier := ih (n:=n) (show a*k ≤ n by omega)
      have raised : a^(k+1)*(k+1) ≤ (n+1).choose (k+1)*(k+1) := by
        calc
          _ = (a*(k+1))*a^k := by ring
          _ ≤ (n+1)*n.choose k := Nat.mul_le_mul size earlier
          _ = _ := Nat.add_one_mul_choose_eq n k
      by_contra! bad
      exact (not_lt_of_ge raised) (Nat.mul_lt_mul_of_pos_right bad (Nat.succ_pos k))

/-- Integral version of the entropy bound for the five-factor ratio. -/
theorem ratio_bound (m : ℕ) :
    (30*m).choose (15*m)*(15*m).choose (10*m) ≤ (6*m).choose m*(2^19*3^14)^m := by
  let A := (30*m).choose (15*m)
  let C := (6*m).choose m
  have first : A ≤ 2^(30*m) := by
    simpa only [one_pow,mul_one] using choose_weight (30*m) (15*m) 1 (by omega)
  have next := choose_weight (15*m) (10*m) 2 (by omega)
  have last : 6^m ≤ C := power_le_choose (by decide) le_rfl
  have scaled : (A*(15*m).choose (10*m))*2^(10*m) ≤ (C*(2^19*3^14)^m)*2^(10*m) := by
    calc
      _ = A*((15*m).choose (10*m)*2^(10*m)) := Nat.mul_assoc ..
      _ ≤ 2^(30*m)*3^(15*m) := Nat.mul_le_mul first next
      _ = (2^30*3^15)^m := by rw [mul_pow,pow_mul,pow_mul]
      _ = (6*(2^19*3^14)*2^10)^m := congrArg (fun v : ℕ => v^m) (by decide)
      _ = (6^m*(2^19*3^14)^m)*2^(10*m) := by
        rw [mul_pow,mul_pow,pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ last)
  change A*(15*m).choose (10*m) ≤ C*(2^19*3^14)^m
  by_contra! bad
  exact (not_lt_of_ge scaled) (Nat.mul_lt_mul_of_pos_right bad (by positivity))

/-- Transfer a factorial shell bound to an effective linear Chebyshev bound. -/
theorem recurrence_bound (f : ℕ → ℝ) (mono : Monotone f)
    (small : ∀ n<6100, f n ≤ (n:ℝ)^2)
    (step : ∀ m : ℕ, f (30*m) ≤ 29*m+f (5*m)) (n : ℕ) :
    f n ≤ (7/6)*n+6100^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<6100
    · have one : (n:ℝ) ≤ 6100 := by exact_mod_cast (Nat.le_of_lt hn)
      have square := pow_le_pow_left₀ (Nat.cast_nonneg n) one 2
      have bound := small n hn
      linarith only [bound,square,Nat.cast_nonneg (α:=ℝ) n]
    · let m := (n+29)/30
      have near : 30*m≤n+29 := by dsimp [m]; omega
      have shell := (mono (show n ≤ 30*m by dsimp [m]; omega)).trans (step m)
      have lower : f (5*m) ≤ (7/6)*(5*(m:ℝ))+6100^2 := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using ih (5*m) (by omega)
      have margin := recurrence_arithmetic (n:=n) (m:=m) (by omega) near
      linarith only [shell,lower,margin]

end Fleet687.ChebyshevStep

#print axioms Fleet687.ChebyshevStep.choose_weight
#print axioms Fleet687.ChebyshevStep.power_le_choose
#print axioms Fleet687.ChebyshevStep.ratio_bound
#print axioms Fleet687.ChebyshevStep.recurrence_bound
