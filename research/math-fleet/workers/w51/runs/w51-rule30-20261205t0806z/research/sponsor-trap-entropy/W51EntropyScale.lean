import Std

/-! A discrete interpretation of the two rational growth certificates.
The initial and doubling thresholds use exact integer powers. -/
namespace W51.EntropyScale

set_option maxRecDepth 8192

private theorem initial : 1000000*2656^1888 ≤ 58386*2660^1888 := by decide +kernel
private theorem doubling : 2*2656^461 ≤ 2660^461 := by decide +kernel

theorem ratio (k n : Nat) (enough : 1888+461*k≤n) :
    1000000*2656^n*2^k ≤ 58386*2660^n := by
  have blocks : 1000000*2656^(1888+461*k)*2^k ≤ 58386*2660^(1888+461*k) := by
    clear enough
    induction k with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.mul_one] using initial
    | succ k ih =>
      rw [show 1888+461*(k+1)=1888+461*k+461 by omega,Nat.pow_add 2656 (1888+461*k) 461,Nat.pow_add 2660 (1888+461*k) 461,Nat.pow_succ 2 k]
      calc 1000000*(2656^(1888+461*k)*2656^461)*(2^k*2)
            = (1000000*2656^(1888+461*k)*2^k)*(2*2656^461) := by ac_rfl
           _ ≤ (58386*2660^(1888+461*k))*2660^461 := Nat.mul_le_mul ih doubling
           _ = _ := by ac_rfl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le enough
  rw [Nat.pow_add 2656 (1888+461*k) t,Nat.pow_add 2660 (1888+461*k) t]
  calc 1000000*(2656^(1888+461*k)*2656^t)*2^k =
         (1000000*2656^(1888+461*k)*2^k)*2656^t := by ac_rfl
       _ ≤ (58386*2660^(1888+461*k))*2660^t := Nat.mul_le_mul blocks (Nat.pow_le_pow_left (by decide) t)
       _ = _ := by ac_rfl

theorem halving (k n physical candidates : Nat) (enough : 1888+461*k≤n)
    (comparison : 58386*physical*2660^n ≤ 1000000*candidates*2656^n) :
    2^k*physical ≤ candidates := by
  have r := ratio k n enough
  have h : (2^k*physical)*(58386*2660^n) ≤ candidates*(58386*2660^n) := by
    calc (2^k*physical)*(58386*2660^n) = (58386*physical*2660^n)*2^k := by ac_rfl
         _ ≤ (1000000*candidates*2656^n)*2^k := Nat.mul_le_mul_right _ comparison
         _ = candidates*(1000000*2656^n*2^k) := by ac_rfl
         _ ≤ candidates*(58386*2660^n) := Nat.mul_le_mul_left _ r
  exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))

#print axioms ratio
#print axioms halving
end W51.EntropyScale
