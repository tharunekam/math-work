import W51CoverageArithmetic
import W51CoveragePhysical
import W51SevenCatalogue

/-! Exact first times by which all admissible seven-center-bit/eastern
observations occur directly at the singleton center. -/

namespace W51.CenterCoverage.Result

open W51.CenterCoverage W51.CenterCoverage.Physical W51.CenterCoverage.Chain W51.CenterCoverage.Arithmetic
open W51.SevenHistory W51.SevenCatalogue

def OccursBy (s : Nat → Int → Bool) (T w : Nat) (z : Bool) : Prop :=
  ∃ A, A+7≤T ∧ (∀ j, j<7 → s (A+j) 0=w.testBit j) ∧ s (A+7) 1=z

def Covers (s : Nat → Int → Bool) (T : Nat) : Prop :=
  ∀ w, w<128 → ∀ z, allowed w z=true → OccursBy s T w z

def CoversEarlier (s : Nat → Int → Bool) (T : Nat) : Prop :=
  ∀ w, w<128 → ∀ z, allowed w z=true → (w≠0 ∨ z=true) → OccursBy s T w z

private theorem extend (s : Nat → Int → Bool) {B T w : Nat} {z : Bool}
    (small : B≤T) (h : OccursBy s B w z) : OccursBy s T w z := by
  obtain ⟨A,lim,mid,last⟩ := h
  exact ⟨A,by omega,mid,last⟩

private theorem occ (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T w : Nat) (hw : w<128) (z : Bool) : (atTime (T+1)).seen.testBit (tag w z)=true ↔ OccursBy s T w z := by
  rw [observation s start update (T+1) w hw z]
  constructor <;> rintro ⟨A,h,x,y⟩ <;> exact ⟨A,by omega,x,y⟩

private theorem last_absent : (atTime 101070).seen.testBit (tag 0 false)=false := by
  have h := checked 124 (by decide)
  change atTime 101070=checkpoint 124 at h
  rw [h] <;> decide +kernel

private theorem prior_absent : (atTime 71645).seen.testBit (tag 64 true)=false := by
  have h := checked 64 (by decide)
  change atTime 71645=checkpoint 64 at h
  rw [h] <;> decide +kernel

private theorem all_marks : ∀ (w : Fin 128) (z : Bool), allowed w.val z=true →
    (checkpoint 125).seen.testBit (tag w.val z)=true := by decide +kernel
private theorem earlier_marks : ∀ (w : Fin 128) (z : Bool), allowed w.val z=true →
    (w.val≠0 ∨ z=true) → (checkpoint 65).seen.testBit (tag w.val z)=true := by decide +kernel

/-- Seven white center bits with a following white eastern cell are the
last admissible observation. By the inclusive age 101070 all have appeared. -/
theorem least_complete (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T : Nat) : Covers s T ↔ 101070≤T := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro early
    have exists_ := all 0 (by decide) false (by decide)
    have bits := (occ s start update 101069 0 (by decide) false).mpr (extend s (by omega) exists_)
    change (atTime 101070).seen.testBit (tag 0 false)=true at bits
    rw [last_absent] at bits
    contradiction
  · intro hi w hw z ok
    apply extend s hi
    apply (occ s start update 101070 w hw z).mp
    have h := checked 125 (by decide)
    change atTime 101071=checkpoint 125 at h
    change (atTime 101071).seen.testBit (tag w z)=true
    rw [h]
    exact all_marks ⟨w,hw⟩ z ok

/-- After excluding the last observation, all others have appeared by
age 71645, with the final new pair at that age having word 64 and eastern black. -/
theorem least_except_last (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T : Nat) : CoversEarlier s T ↔ 71645≤T := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro early
    have exists_ := all 64 (by decide) true (by decide) (Or.inr rfl)
    have bits := (occ s start update 71644 64 (by decide) true).mpr (extend s (by omega) exists_)
    change (atTime 71645).seen.testBit (tag 64 true)=true at bits
    rw [prior_absent] at bits
    contradiction
  · intro hi w hw z ok earlier
    apply extend s hi
    apply (occ s start update 71645 w hw z).mp
    have h := checked 65 (by decide)
    change atTime 71646=checkpoint 65 at h
    change (atTime 71646).seen.testBit (tag w z)=true
    rw [h]
    exact earlier_marks ⟨w,hw⟩ z ok earlier

#print axioms OccursBy
#print axioms Covers
#print axioms CoversEarlier
#print axioms least_complete
#print axioms least_except_last
end W51.CenterCoverage.Result
