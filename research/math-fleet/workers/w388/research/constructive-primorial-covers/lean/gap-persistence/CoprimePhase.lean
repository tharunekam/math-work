import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import PhaseDeletion

namespace W388GapPersistence

/-- The first product period contains a copy in which the prescribed old
    unit is removed by the added coprime modulus. -/
theorem choose_middle_copy {m q b : Nat} (mpos : 0 < m) (qpos : 0 < q)
    (old : b < m) (cop : m.Coprime q) :
    ∃ i, i < q ∧ q ∣ b+i*m := by
  let z := Nat.chineseRemainder cop b 0
  have bound : (z : Nat) < m*q := Nat.chineseRemainder_lt_mul cop b 0 mpos.ne' qpos.ne'
  have congr : (z : Nat)%m=b := by
    calc
      (z : Nat)%m = b%m := z.2.1
      _ = b := Nat.mod_eq_of_lt old
  have eq : b+((z : Nat)/m)*m=(z : Nat) := by
    rw [Nat.mul_comm ((z : Nat)/m) m]
    simpa only [congr] using Nat.mod_add_div (z : Nat) m
  refine ⟨(z : Nat)/m, (Nat.div_lt_iff_lt_mul mpos).2 (by simpa only [Nat.mul_comm] using bound),?_⟩
  rw [eq]
  exact Nat.modEq_zero_iff_dvd.mp z.2.2

/-- An interior old unit fixes the new prime class. All remaining
    requirements can then be tested on the original interval. -/
theorem product_gap_with_deleted_unit {m q a b c : Nat}
    (prime : q.Prime) (fresh : ¬q ∣ m) (ab : a < b) (bc : b < c) (cm : c < m)
    (middleUnit : m.Coprime b) :
    (∃ i, i < q ∧ IsGap (m*q) (a+i*m) (c+i*m)) ↔
      m.Coprime a ∧ m.Coprime c ∧ ¬q ∣ separation b a ∧ ¬q ∣ separation b c ∧
      ∀ x, a < x → x < c → m.Coprime x → q ∣ separation b x := by
  have ac : a < c := Nat.lt_trans ab bc
  have unit := fun x (h : ¬q ∣ x) => prime.coprime_iff_not_dvd.mpr h
  constructor
  · rintro ⟨i,copy,gap⟩
    have deleted : q ∣ b+i*m := by
      by_contra kept
      have old : m.Coprime (b+i*m) := by
        simpa only [Nat.Coprime,Nat.gcd_add_mul_right_right] using middleUnit
      exact gap.2.2.2.2 (b+i*m) (by omega) (by omega) (old.mul_left (unit _ kept))
    exact (selected_copy_isGap_iff ac cm copy prime.two_le unit deleted).mp gap
  · intro profile
    obtain ⟨i,copy,hit⟩ := choose_middle_copy (by omega : 0 < m) prime.pos (by omega : b < m)
      (prime.coprime_iff_not_dvd.mpr fresh).symm
    exact ⟨i,copy,(selected_copy_isGap_iff ac cm copy prime.two_le unit hit).mpr profile⟩

#print axioms choose_middle_copy
#print axioms product_gap_with_deleted_unit

end W388GapPersistence
