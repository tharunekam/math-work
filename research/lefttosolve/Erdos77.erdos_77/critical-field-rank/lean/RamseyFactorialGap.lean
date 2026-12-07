module
prelude
public import Init.ByCases
public import Init.RCases
public import Init.Data.Nat.Mod
public import Init.Data.Nat.Lemmas
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*factorial k

theorem small_factorial_gap : ∀ k : Fin 25, 0<k.val →
    4*(k.val^k.val)^2<8^k.val*(factorial k.val)^2 := by decide +kernel

theorem numeric_gap (k : Nat) (hk : 25≤k) : 4*121^k<128^k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ih (by decide))
      (Nat.mul_lt_mul_of_pos_left (by decide) (show 0<128^(25+d) from Nat.pow_pos (by decide : 0<128)))

/-- The fixed rational upper bound 11/4 for e supplies a uniform
strict squared factorial estimate from the 25th term onward. -/
theorem large_factorial_gap (k f : Nat) (hk : 25≤k) (fp : 0<f)
    (ratio : 4^k*k^k≤11^k*f) : 4*(k^k)^2<8^k*f^2 := by
  have a : 4^k*4^k=16^k := (Nat.mul_pow 4 4 k).symm
  have b : 11^k*11^k=121^k := (Nat.mul_pow 11 11 k).symm
  have c : 16^k*8^k=128^k := (Nat.mul_pow 16 8 k).symm
  have lift : 16^k*(4*(k^k)^2)≤(4*121^k)*f^2 := by
    calc
      _ = 4*((4^k*k^k)*(4^k*k^k)) := by rw [←a,Nat.pow_two]; ac_rfl
      _ ≤ 4*((11^k*f)*(11^k*f)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ratio ratio)
      _ = _ := by rw [←b,Nat.pow_two]; ac_rfl
  have strict := Nat.mul_lt_mul_of_pos_right (numeric_gap k hk) (show 0<f^2 from Nat.pow_pos fp)
  have final : 128^k*f^2=16^k*(8^k*f^2) := by rw [←c,Nat.mul_assoc]
  rw [final] at strict
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt lift strict)

theorem factorial_gap (k : Nat) (kp : 0<k) (f : Nat) (fp : 0<f)
    (small : k<25 → f=factorial k) (ratio : 25≤k → 4^k*k^k≤11^k*f) :
    4*(k^k)^2<8^k*f^2 := by
  by_cases h : k<25
  · rw [small h]
    exact small_factorial_gap ⟨k,h⟩ kp
  · exact large_factorial_gap k f (by omega) fp (ratio (by omega))

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.small_factorial_gap
#print axioms Erdos77RamseyEntropy.numeric_gap
#print axioms Erdos77RamseyEntropy.large_factorial_gap
#print axioms Erdos77RamseyEntropy.factorial_gap
