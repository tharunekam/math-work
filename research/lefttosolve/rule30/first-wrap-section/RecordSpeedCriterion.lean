prelude
import RecordSpeed
import RecordThickness
import ExceptionalDensity

namespace Rule30RecordSpeedCriterion
open Rule30PairSeparation (RuleLaw)
open Rule30DyadicCoordinates (record)
open Rule30SparsePairs (sparse mass)
open Rule30SectionDensity (correct)
open Rule30DiagonalCensus (oddRecord correctedHere)
open Rule30ExceptionalDensity (tested corrections)
open Rule30WrapPhase (total weight)

def position (x : Nat→Int→Bool) (r : Nat) := record x (2^r)

private theorem tests_mono (f : Nat→Bool) (i j : Nat) (le:i≤j) : tested f i≤tested f j := by
  induction j with
  | zero=>
    have h:i=0:=by omega
    subst i
    exact Nat.le_refl _
  | succ j ih=>
    by_cases eq:i=j+1
    · subst i;exact Nat.le_refl _
    · have h:=ih (by omega)
      rw [tested];omega

private theorem same (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m : Nat) : correct x m=correctedHere (m+1) := by
  have eq: Rule30PairedRecords.Agrees x (m+1) ↔ correctedHere (m+1)=true := by
    unfold correctedHere
    rw [Rule30FirstWrap.clearRay_iff]
    exact Rule30FirstWrap.finite_ring_criterion x ux seed _ (by omega)
  cases h:correct x m
  · cases v:correctedHere (m+1)
    · rfl
    · have t:correct x m=true:=beq_iff_eq.mpr (eq.mpr v)
      exact Bool.noConfusion (t.symm.trans h)
  · exact (eq.mp (beq_iff_eq.mp h)).symm

/-- Subsequence speed at most two suffices for zero-density first-wrap
corrections. The dyadic records may have either parity, and may have unbounded gaps. -/
theorem corrections_sparse (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (rate : Rule30RecordSpeed.slow (position x)) :
    sparse (correct x) := by
  by_cases tail:∃a,∀r,a≤r→position x r%2=0
  · obtain ⟨a,even⟩:=tail
    have inc (r : Nat) : position x r<position x (r+1) := by
      unfold position
      rw [Nat.pow_succ,show 2^r*2=2^r+2^r by omega]
      exact Rule30DyadicCoordinates.record_strict x ux seed _ (Nat.two_pow_pos _)
    have runs:=Rule30RecordSpeed.runs_of_slow _ inc a even rate
    apply Rule30RecordThickness.corrections_sparse x ux seed
    intro L;obtain ⟨r,z,_,win⟩:=runs L
    exact ⟨r,z,win⟩
  · have many : ∀k:Nat, ∃r,k≤tested (oddRecord x) r := by
      intro k
      induction k with
      | zero=>exact ⟨0,Nat.zero_le _⟩
      | succ k ih=>
        obtain ⟨r,old⟩:=ih
        have odd:∃s,r≤s ∧ position x s%2=1:=by
          apply Classical.byContradiction;intro h
          apply tail;refine ⟨r,?_⟩
          intro i hi
          have no:position x i%2≠1:=fun q=>h ⟨i,hi,q⟩
          omega
        obtain ⟨s,le,hit⟩:=odd
        have h:oddRecord x s=true:=by unfold oddRecord;exact decide_eq_true hit
        have prev:=tests_mono (oddRecord x) r s le
        refine ⟨s+1,?_⟩
        simp only [tested,h,if_true];omega
    have stock:=Rule30ExceptionalDensity.sparse_of_unbounded_odd x ux seed many
    have shifted (N : Nat) : mass (correct x) N≤corrections (N+1) := by
      induction N with
      | zero=>exact Nat.zero_le _
      | succ N ih=>
        change mass (correct x) N+weight (correct x N)≤corrections (N+1)+weight (correctedHere (N+1))
        rw [same x ux seed N];exact Nat.add_le_add_right ih _
    intro k
    obtain ⟨b,h⟩:=stock (2*k)
    refine ⟨b+1,?_⟩
    intro N lim
    have U:=Nat.le_trans (Nat.mul_le_mul_left (2*k) (shifted N)) (h (N+1) (by omega))
    rw [Nat.mul_assoc] at U
    omega

end Rule30RecordSpeedCriterion
#print axioms Rule30RecordSpeedCriterion.corrections_sparse
