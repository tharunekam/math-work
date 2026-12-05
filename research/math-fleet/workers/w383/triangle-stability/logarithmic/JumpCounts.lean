import Mathlib
import ClockSpacing

namespace Rule30TriangleLog
open Rule30LeftClocks

noncomputable def jumps (v : Nat → Nat → Bool) (n : Nat) : Finset Nat := by
  classical
  exact (Finset.range n).filter (fun j=>¬EventuallyPeriodic (v (j+1)) (clock v j))

theorem mem_jumps (v : Nat → Nat → Bool) (n j : Nat) :
    j∈jumps v n ↔ j<n ∧ ¬EventuallyPeriodic (v (j+1)) (clock v j) := by
  classical
  simp [jumps]

theorem jumps_step (v : Nat → Nat → Bool) (n : Nat) :
    (jumps v (n+1)).card=(jumps v n).card ∨
      (jumps v (n+1)).card=(jumps v n).card+1 := by
  classical
  by_cases keep : EventuallyPeriodic (v (n+1)) (clock v n)
  · left
    simp [jumps,Finset.range_succ,Finset.filter_insert,keep]
  · right
    simp [jumps,Finset.range_succ,Finset.filter_insert,keep]

theorem clock_exact_count (v : Nat → Nat → Bool) (n : Nat) :
    clock v n=2^(jumps v n).card := by
  classical
  induction n with
  | zero => simp [jumps,clock]
  | succ n ih =>
    by_cases keep : EventuallyPeriodic (v (n+1)) (clock v n)
    · rw [clock_keep keep,ih]
      simp [jumps,Finset.range_succ,Finset.filter_insert,keep]
    · rw [clock_jump keep,ih]
      simp [jumps,Finset.range_succ,Finset.filter_insert,keep,Nat.pow_succ,Nat.mul_comm]

theorem first_count (v : Nat → Nat → Bool) (n k : Nat) (h : k≤(jumps v n).card) :
    ∃ i, i≤n ∧ (jumps v i).card=k := by
  induction n with
  | zero =>
    have e : (jumps v 0).card=0 := by simp [jumps]
    exact ⟨0,by omega,by omega⟩
  | succ n ih =>
    by_cases prior : k≤(jumps v n).card
    · obtain ⟨i,hi,e⟩:=ih prior
      exact ⟨i,by omega,e⟩
    · have shift:=jumps_step v n
      exact ⟨n+1,by omega,by omega⟩

theorem clock_mono (v : Nat → Nat → Bool) {i n : Nat} (hi : i≤n) :
    clock v i≤clock v n := by
  rw [clock_exact_count,clock_exact_count]
  apply Nat.pow_le_pow_right (by decide)
  apply Finset.card_le_card
  intro j hj
  exact (mem_jumps ..).2 ⟨by have h:=(mem_jumps ..).1 hj; omega,((mem_jumps ..).1 hj).2⟩

theorem jump_white_from (v : Nat → Nat → Bool)
    (base : ∀t, v 0 t=false ∧ v 1 t=false) (law : Chain v) (n j : Nat) (hj : j∈jumps v n)
    (t : Nat) (age : n*clock v n≤t) : v j t=false := by
  obtain ⟨lt,broken⟩:=(mem_jumps ..).1 hj
  obtain ⟨T,off,_⟩:=jump_marks base law j broken
  have prefix:=prefix_bound v base law n
  exact constant_from_cycle (clock_pos v n) (prefix j (by omega)) off t age

theorem usable_jumps (v : Nat → Nat → Bool) (n : Nat) :
    (jumps v n).card≤((jumps v n).filter (fun j=>8≤j)).card+8 := by
  classical
  let a:=(jumps v n).filter (fun j=>8≤j)
  have sub : jumps v n⊆a∪Finset.range 8 := by
    intro j hj
    by_cases usable : 8≤j
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,usable⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have b:=(Finset.card_le_card sub).trans (Finset.card_union_le a (Finset.range 8))
  simpa [a] using b

end Rule30TriangleLog
#print axioms Rule30TriangleLog.clock_exact_count
#print axioms Rule30TriangleLog.first_count
#print axioms Rule30TriangleLog.clock_mono
#print axioms Rule30TriangleLog.jump_white_from
#print axioms Rule30TriangleLog.usable_jumps
