import JointSectorBudget

/-!
# Attainment of the two-sector valuation bound

The two rows are witnesses for the abstract admissibility and ambient-budget
inequalities. Their ordinary Euler factors already dominate the sector ratios
before the exceptional correction is applied.
-/

namespace Erdos1052.JointSectorBudget

private def first : Sector := ⟨1, 0, 1029055, 5513218, 35701, 35700⟩
private def second : Sector := ⟨1, 0, 1035689, 5548760, 36901, 36900⟩

set_option exponentiation.threshold 800 in
private theorem admissible_of_raw (s : Sector) (hb : s.five ≤ 1)
    (ha : 0 < s.v + s.five) (hd : 0 < s.eDen) (lo : bottom s < top s)
    (hi : top s*s.eDen ≤ bottom s*s.eNum) : Admissible s := by
  refine ⟨hb, ha, ?_, ?_, hd⟩
  · calc
      (2^761-1)*bottom s ≤ 2^761*bottom s := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < 2^761*top s := Nat.mul_lt_mul_of_pos_left lo (Nat.pow_pos (by decide))
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul (Nat.le_succ correctionDen) hi

set_option exponentiation.threshold 5548760 in
private theorem first_ok : Admissible first :=
  admissible_of_raw first (by decide) (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 5548760 in
private theorem second_ok : Admissible second :=
  admissible_of_raw second (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Two distinct factor-five sectors attain total valuation 2064744 under the
abstract joint Euler budget, even with unequal valuations and zero binary
numerator shifts. -/
theorem distinct_two_sector_attainment :
    ∃ s t : Sector, s.v < t.v ∧ s.five = 1 ∧ t.five = 1 ∧ s.B = 0 ∧ t.B = 0 ∧
      (∀ r ∈ [s,t], Admissible r) ∧ Ambient [s,t] ∧ sumBy Sector.v [s,t] = 2064744 := by
  refine ⟨first, second, by decide, rfl, rfl, rfl, rfl, ?_, ?_, by decide⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact first_ok
    · exact second_ok
  · unfold Ambient
    decide

#print axioms distinct_two_sector_attainment

end Erdos1052.JointSectorBudget
