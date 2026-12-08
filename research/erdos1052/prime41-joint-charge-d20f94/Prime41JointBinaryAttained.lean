import Prime41JointChargeAttained

/-! Simultaneous attainment of the joint valuation and binary-exponent bounds
in the abstract two-sector model. -/

namespace Erdos1052.JointSectorBudget

set_option exponentiation.threshold 11061974 in
/-- Powers of two strictly bracketing the realized abstract valuation. -/
theorem attained_binary_bracket :
    2^11061973 < 41^2064744 ∧ 41^2064744 < 2^11061974 := by decide

/-- The same two rows attain the valuation bound together with the smallest
compatible binary exponent and the indicated congruence-class witness. -/
theorem simultaneous_two_sector_attainment :
    ∃ s t : Sector, s.v < t.v ∧ s.five = 1 ∧ t.five = 1 ∧ s.B = 0 ∧ t.B = 0 ∧
      (∀ r ∈ [s,t], Admissible r) ∧ Ambient [s,t] ∧ sumBy Sector.v [s,t] = 2064744 ∧
      41^(sumBy Sector.v [s,t]) < 2^11061974 ∧
      11061974 + 2 ≤ 11061978 ∧ 11061978 % 4 = 2 := by
  obtain ⟨s, t, ht, sf, tf, sb, tb, ok, amb, hv⟩ := distinct_two_sector_attainment
  refine ⟨s, t, ht, sf, tf, sb, tb, ok, amb, hv, ?_, by decide, by decide⟩
  rw [hv]
  exact attained_binary_bracket.2

/-- The same two rows attain the valuation bound together with the smallest
compatible binary exponent and the indicated congruence-class witness. -/
theorem simultaneous_prime_euler_attainment :
    ∃ s t : Sector, s.v < t.v ∧ s.five = 1 ∧ t.five = 1 ∧ s.B = 0 ∧ t.B = 0 ∧
      s.eNum = s.eDen+1 ∧ t.eNum = t.eDen+1 ∧ PrimeDenominator s.eDen ∧ PrimeDenominator t.eDen ∧
      s.eDen = 35747 ∧ t.eDen = 36997 ∧ (∀ r ∈ [s,t], Admissible r) ∧ Ambient [s,t] ∧ sumBy Sector.v [s,t] = 2064744 ∧
      41^(sumBy Sector.v [s,t]) < 2^11061974 ∧
      11061974 + 2 ≤ 11061978 ∧ 11061978 % 4 = 2 := by
  obtain ⟨s,t,ht,sf,tf,sb,tb,sd,td,sn,tn,sp,tp,ok,amb,hv⟩ := prime_euler_two_sector_attainment
  refine ⟨s,t,ht,sf,tf,sb,tb,sn,tn,sp,tp,sd,td,ok,amb,hv,?_,by decide,by decide⟩
  rw [hv]
  exact attained_binary_bracket.2

#print axioms attained_binary_bracket
#print axioms simultaneous_two_sector_attainment
#print axioms simultaneous_prime_euler_attainment

end Erdos1052.JointSectorBudget
