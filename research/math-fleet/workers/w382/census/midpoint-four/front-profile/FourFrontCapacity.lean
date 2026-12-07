import FourMidpointRank22
import FrontReachability

namespace Erdos142Interval90.FourFronts
open Erdos142Interval90.SparseMidpoint
open Erdos142Interval90.SparseMidpoint.FourSites

private theorem equal_on_of_equal_count (p q : Nat → Bool) (xs : List Nat) :
    (∀ i ∈ xs, p i = true → q i = true) → xs.countP p = xs.countP q →
      ∀ i ∈ xs, p i = q i := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro incl equal
    have incl' : ∀ i ∈ xs, p i = true → q i = true :=
      fun i hi => incl i (List.mem_cons_of_mem a hi)
    have le := List.countP_mono_left (l := xs) incl'
    have atHead : p a = q a := by
      cases hp : p a <;> cases hq : q a <;> try rfl
      · simp [List.countP_cons, hp, hq] at equal
        omega
      · have h := incl a (by simp) hp
        simp [hq] at h
    have tail : xs.countP p = xs.countP q := by
      cases v : q a <;> simpa [List.countP_cons, atHead, v] using equal
    intro i hi
    rcases List.mem_cons.mp hi with rfl | inside
    · exact atHead
    · exact ih incl' tail i inside

def sameFront (w p : Nat) : Bool :=
  (List.range 12).all (fun i => w.testBit i == p.testBit i)

def reaches22 (p : Nat) : Bool := rightWords22.any (fun w => sameFront w p)

def frontCapacity (p : Nat) : Nat :=
  if p ∈ exceptions then 20 else if reaches22 p then 22 else 21

private def correctRight (w : Nat) : Bool :=
  clean 45 w && decide ((List.range 45).countP w.testBit = 22)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem checkedRight : rightWords22.all correctRight = true := by decide +kernel

private theorem valid_word {w : Nat} (h : w ∈ rightWords22) :
    Free w.testBit 45 ∧ (List.range 45).countP w.testBit = 22 := by
  obtain ⟨cleaned,n⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp checkedRight w h)
  exact ⟨free_of_clean cleaned,of_decide_eq_true n⟩

private theorem ceiling_and_projection {s : Nat → Bool} {p : Nat}
    (free : Free s 45) (front : HasFront s p) (size : (List.range 12).countP p.testBit = 4)
    (large : 22 ≤ (List.range 45).countP s) :
    (List.range 45).countP s = 22 ∧ reaches22 p = true := by
  have same : (List.range 12).countP s = (List.range 12).countP p.testBit := by
    apply List.countP_congr
    intro i hi
    exact front i (List.mem_range.mp hi)
  obtain ⟨cap,w,member,fixed⟩ := classified_half free large (by omega : (List.range 12).countP s ≤ 4)
  have exactSites := equal_on_of_equal_count w.testBit s (List.range 45)
    (fun i _ occ => (fixed i occ).2) ((valid_word member).2.trans cap.symm)
  refine ⟨cap,List.any_eq_true.mpr ⟨w,member,List.all_eq_true.mpr ?_⟩⟩
  intro i inside
  have lt := List.mem_range.mp inside
  exact beq_iff_eq.mpr ((exactSites i (List.mem_range.mpr (by omega))).trans (front i lt))

theorem exact_front_capacity {p : Nat} (within : p < 4096) (safe : clean 12 p = true)
    (size : (List.range 12).countP p.testBit = 4) :
    (∀ s : Nat → Bool, Free s 45 → HasFront s p → (List.range 45).countP s ≤ frontCapacity p) ∧
    (∃ s : Nat → Bool, Free s 45 ∧ (List.range 45).countP s = frontCapacity p ∧ HasFront s p) := by
  by_cases low : p ∈ exceptions
  · simpa [frontCapacity,low] using exceptional_capacity low
  · cases high : reaches22 p with
    | true =>
      have value : frontCapacity p = 22 := by simp [frontCapacity,low,high]
      rw [value]
      constructor
      · intro s free front
        by_cases large : 22 ≤ (List.range 45).countP s
        · have exactSize := (ceiling_and_projection free front size large).1
          omega
        · omega
      · obtain ⟨w,member,prefix⟩ := List.any_eq_true.mp high
        refine ⟨w.testBit,(valid_word member).1,(valid_word member).2,?_⟩
        intro i hi
        exact beq_iff_eq.mp (List.all_eq_true.mp prefix i (List.mem_range.mpr hi))
    | false =>
      have value : frontCapacity p = 21 := by simp [frontCapacity,low,high]
      rw [value]
      have bound (s : Nat → Bool) (free : Free s 45) (front : HasFront s p) :
          (List.range 45).countP s ≤ 21 := by
        by_contra excess
        have hit := (ceiling_and_projection free front size (by omega)).2
        simp [high] at hit
      obtain ⟨s,free,large,front⟩ := (reach_iff within safe size).mpr low
      exact ⟨bound,s,free,Nat.le_antisymm (bound s free front) large,front⟩

private def admissible (p : Nat) : Bool :=
  clean 12 p && decide ((List.range 12).countP p.testBit = 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem capacity_histogram :
    let fronts := (List.range 4096).filter admissible
    fronts.length = 477 ∧ fronts.countP (fun p => decide (frontCapacity p = 20)) = 4 ∧
      fronts.countP (fun p => decide (frontCapacity p = 21)) = 348 ∧
      fronts.countP (fun p => decide (frontCapacity p = 22)) = 125 := by decide +kernel

#print axioms exact_front_capacity
#print axioms capacity_histogram
end Erdos142Interval90.FourFronts
