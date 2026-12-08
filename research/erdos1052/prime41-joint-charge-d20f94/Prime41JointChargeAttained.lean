import JointSectorBudget

/-!
# Attainment of the two-sector valuation bound

The two rows are witnesses for the abstract admissibility and ambient-budget
inequalities. Their ordinary Euler factors already dominate the sector ratios
before the exceptional correction is applied.
-/

namespace Erdos1052.JointSectorBudget

private def first : Sector := ⟨1, 0, 1029055, 5513218, 35748, 35747⟩
private def second : Sector := ⟨1, 0, 1035689, 5548760, 36998, 36997⟩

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

/-- The elementary primality criterion: the only divisors are one and the number itself. -/
def PrimeDenominator (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

private theorem prime_by_division {n cutoff : Nat} (hn : 2 ≤ n) (bound : n < cutoff*cutoff)
    (checked : ∀ d : Fin cutoff, 2 ≤ d.val → n % d.val ≠ 0) : PrimeDenominator n := by
  refine ⟨hn, ?_⟩
  intro d divides
  obtain ⟨k, h⟩ := divides
  by_cases d1 : d = 1
  · exact Or.inl d1
  by_cases k1 : k = 1
  · exact Or.inr (by simpa [k1] using h.symm)
  have dp : 2 ≤ d := by
    cases d with
    | zero => simp at h; omega
    | succ d => omega
  have kp : 2 ≤ k := by
    cases k with
    | zero => simp at h; omega
    | succ k => omega
  by_cases dc : d < cutoff
  · exact False.elim (checked ⟨d,dc⟩ dp (Nat.mod_eq_zero_of_dvd ⟨k,h⟩))
  · have kc : k < cutoff := by
      apply Nat.lt_of_not_ge
      intro kl
      have large := Nat.mul_le_mul (Nat.le_of_not_gt dc) kl
      omega
    have kd : k ∣ n := ⟨d, h.trans (Nat.mul_comm _ _)⟩
    exact False.elim (checked ⟨k,kc⟩ kp (Nat.mod_eq_zero_of_dvd kd))

set_option maxRecDepth 12000 in
private theorem first_prime : PrimeDenominator 35747 :=
  prime_by_division (cutoff:=193) (by decide) (by decide) (by decide)

set_option maxRecDepth 12000 in
private theorem second_prime : PrimeDenominator 36997 :=
  prime_by_division (cutoff:=193) (by decide) (by decide) (by decide)

/-- Two distinct factor-five sectors attain total valuation 2064744 under the
abstract joint Euler budget, even with unequal valuations and zero binary
numerator shifts. -/
theorem prime_euler_two_sector_attainment :
    ∃ s t : Sector, s.v < t.v ∧ s.five = 1 ∧ t.five = 1 ∧ s.B = 0 ∧ t.B = 0 ∧
      s.eDen = 35747 ∧ t.eDen = 36997 ∧ s.eNum = s.eDen+1 ∧ t.eNum = t.eDen+1 ∧
      PrimeDenominator s.eDen ∧ PrimeDenominator t.eDen ∧
      (∀ r ∈ [s,t], Admissible r) ∧ Ambient [s,t] ∧ sumBy Sector.v [s,t] = 2064744 := by
  refine ⟨first, second, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, first_prime, second_prime, ?_, ?_, by decide⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact first_ok
    · exact second_ok
  · unfold Ambient
    decide

/-- Two distinct factor-five sectors attain total valuation 2064744 under the
abstract joint Euler budget, even with unequal valuations and zero binary
numerator shifts. -/
theorem distinct_two_sector_attainment :
    ∃ s t : Sector, s.v < t.v ∧ s.five = 1 ∧ t.five = 1 ∧ s.B = 0 ∧ t.B = 0 ∧
      (∀ r ∈ [s,t], Admissible r) ∧ Ambient [s,t] ∧ sumBy Sector.v [s,t] = 2064744 := by
  obtain ⟨s,t,order,hf,tf,hb,tb,_,_,_,_,_,_,ok,ambient,total⟩ := prime_euler_two_sector_attainment
  exact ⟨s,t,order,hf,tf,hb,tb,ok,ambient,total⟩

#print axioms prime_euler_two_sector_attainment
#print axioms distinct_two_sector_attainment

end Erdos1052.JointSectorBudget
