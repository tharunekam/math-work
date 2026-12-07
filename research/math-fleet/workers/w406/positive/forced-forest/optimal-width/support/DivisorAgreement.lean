import Init

namespace MathFleet.W406.DivisorAgreement

/-- For the large inputs, the original W114 classifier first tests a gcd with
the product bin, then always tests the primorial when that gcd equals q. -/
def originalGate (q primorial bin : Nat) (bloom extra : Bool) : Bool :=
  let g := Nat.gcd q (primorial*bin)
  decide (1<g ∧ g<q) ||
    ((decide (q≤1) || decide (g=q) || bloom) &&
      (decide (499<q ∧ Nat.gcd q primorial ≠ 1) || extra))

private theorem gcd_above_one {q n d : Nat} (nq : 0<q) (hd : 1<d)
    (dq : d∣q) (dn : d∣n) : 1<Nat.gcd q n := by
  exact Nat.lt_of_lt_of_le hd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n nq) (Nat.dvd_gcd dq dn))

theorem divisor_agrees {q d primorial bin : Nat} (large : 499<q) (proper : 1<d)
    (dq : d∣q) (dp : d∣primorial) (bloom extra : Bool) :
    originalGate q primorial bin bloom extra = true := by
  have qpos : 0<q := by omega
  have expanded : d∣primorial*bin := Nat.dvd_trans dp (Nat.dvd_mul_right _ _)
  have first := gcd_above_one qpos proper dq expanded
  have second := gcd_above_one qpos proper dq dp
  have bounded := Nat.le_of_dvd qpos (Nat.gcd_dvd_left q (primorial*bin))
  by_cases h : Nat.gcd q (primorial*bin)<q
  · simp [originalGate,first,h]
  · have equal : Nat.gcd q (primorial*bin)=q := by omega
    have different : Nat.gcd q primorial≠1 := by omega
    simp [originalGate,equal,large,different]

#print axioms divisor_agrees
end MathFleet.W406.DivisorAgreement
