import Init

namespace Erdos28.DigitProgram

theorem boundAfterGrouping {b n lo M W q k e : Nat} (hb : 0 < b) (big : 2*lo ≤ b^n)
    (upper : b^n-lo ≤ (W^q)^2*((2*b^k-1)^M.log2*M)) (saved : k*M.log2+e ≤ n) :
    b^e ≤ 2^(M.log2+1)*M*(W^q)^2 := by
  let s := M.log2
  let c := (W^q)^2
  have doubled : b^n ≤ 2*(c*((2*b^k-1)^s*M)) := by
    change b^n-lo ≤ c*((2*b^k-1)^s*M) at upper
    omega
  have single : (2*b^k-1)^s ≤ 2^s*b^(k*s) := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have h : b^(k*s)*b^e ≤ b^(k*s)*(2^(s+1)*M*c) := calc
    b^(k*s)*b^e = b^(k*s+e) := (Nat.pow_add ..).symm
    _ ≤ b^n := Nat.pow_le_pow_right hb saved
    _ ≤ 2*(c*((2*b^k-1)^s*M)) := doubled
    _ ≤ 2*(c*((2^s*b^(k*s))*M)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ single))
    _ = b^(k*s)*(2^(s+1)*M*c) := by rw [Nat.pow_succ 2 s]; ac_rfl
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hb)

#print axioms boundAfterGrouping
end Erdos28.DigitProgram
