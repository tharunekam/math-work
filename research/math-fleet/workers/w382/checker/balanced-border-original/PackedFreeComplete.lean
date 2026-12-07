import PackedFree

namespace Erdos142Interval90.PackedFree
open FourTermInterval

/-- On a board contained in the first n bit positions, the packed arithmetic test is complete. -/
theorem check_of_free {w n : Nat} (bounded : w < 2^n) (free : Free w.testBit n) :
    check n w = true := by
  apply List.all_eq_true.mpr
  intro d _
  apply decide_eq_true
  by_cases zero : d=0
  · exact Or.inl zero
  · right
    apply Nat.eq_of_testBit_eq
    intro a
    rw [Nat.zero_testBit]
    cases hit : (aligned w d).testBit a with
    | false => rfl
    | true =>
      simp only [aligned,Nat.testBit_and,shift_at,Bool.and_eq_true] at hit
      obtain ⟨⟨⟨p0,p1⟩,p2⟩,p3⟩ := hit
      have room : a+3*d<n := by
        by_cases h : n ≤ a+3*d
        · have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bounded
              (Nat.pow_le_pow_right Nat.zero_lt_two h))
          exact False.elim (Bool.noConfusion (off.symm.trans p3))
        · omega
      exact False.elim (free a d (by omega) room p0 p1 p2 p3)

theorem check_iff {n w : Nat} (bounded : w < 2^n) : check n w = true ↔ Free w.testBit n :=
  ⟨sound n w, check_of_free bounded⟩

#print axioms check_iff
end Erdos142Interval90.PackedFree
