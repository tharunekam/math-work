import Init

/-! Factor certificates for the prime chain forced by a free third cyclotomic
part. The graph argument is in cyclotomic-suppliers/PRIME-POWER-ROOTS.md. -/
namespace ThreePowerSupplierArithmetic

private theorem odd_quotient (a : Int) (z : Nat) :
    ∃ t : Int, a^(2*z+1)+1=(a+1)*t := by
  induction z with
  | zero => exact ⟨1, by simp [Int.pow_one]⟩
  | succ z ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨a*a*t+1-a, ?_⟩
    rw [show 2*(z+1)+1=(2*z+1)+2 by omega, Int.pow_add]
    grind

/-- For X=A^(2z+1) and even A=2a the rank with coefficient A²/2
has the factor A+1. -/
theorem odd_part_factor (a : Int) (z : Nat) :
    2*a+1 ∣ 1+(2*a)*a*((2*a)^(2*z+1)-1) := by
  obtain ⟨t, ht⟩ := odd_quotient (2*a) z
  exact ⟨1-2*a+(2*a)*a*t, by grind⟩

private theorem pow_mod_period (r k : Nat) :
    2^(r+10*k)%11=2^r%11 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r+10*(k+1)=(r+10*k)+10 by omega, Nat.pow_add, Nat.mul_mod,
        ih, show 2^10%11=1 by decide, Nat.mul_one, Nat.mod_mod]

/-- The table uses the ten possible exponents in one period modulo eleven. -/
theorem eleven_table :
    (List.range 10).filter (fun r =>
      !((List.range 11).any (fun k =>
        decide (1≤k ∧ (1+2^k*(2^r-1))%11=0)))) = [0] := by
  decide +kernel

/-- The base-two residue needed to apply the table is periodic at all lengths. -/
theorem eleven_period (L : Nat) : 2^L%11=2^(L%10)%11 := by
  have step := pow_mod_period (L%10) (L/10)
  rw [Nat.mod_add_div] at step
  exact step

/-- The two small powers of two above the surviving lengths have explicit factors. -/
theorem small_obstructions :
    (11 : Nat) ∣ 1+2^3*(2^4-1) ∧ (7 : Nat) ∣ 1+2*(2^8-1) := by
  decide +kernel

end ThreePowerSupplierArithmetic

#print axioms ThreePowerSupplierArithmetic.odd_part_factor
#print axioms ThreePowerSupplierArithmetic.eleven_table
#print axioms ThreePowerSupplierArithmetic.eleven_period
#print axioms ThreePowerSupplierArithmetic.small_obstructions
