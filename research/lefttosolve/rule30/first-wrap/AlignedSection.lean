prelude
import DiagonalOrigin
import AlignedLagHalving
import PersistentPhases

namespace Rule30AlignedSection
open Rule30PairSeparation (RuleLaw)
open Rule30DiagonalReturn (odd even run profile same)
open Rule30PairedRecords (Agrees)
open Rule30WrapPhase (weight total)

def gate (x : Nat→Int→Bool) (m : Nat) : Nat→Bool
  | 0=> !(odd x m 0)
  | k+1=>gate x m k && !(odd x m (k+1))

theorem pass_iff (x : Nat→Int→Bool) (m k : Nat) : gate x m k=true ↔ ∀i,i≤k→odd x m i=false := by
  induction k with
  | zero=>
    simp only [gate,Bool.not_eq_true']
    constructor
    · intro h i lo
      have z:i=0:=by omega
      subst i
      exact h
    · intro h;exact h 0 (Nat.le_refl 0)
  | succ k ih=>
    rw [gate,Bool.and_eq_true,ih,Bool.not_eq_true'];constructor
    · rintro ⟨u,v⟩ i lo
      by_cases eq:i=k+1
      · subst i;exact v
      · exact u i (by omega)
    · intro h;exact ⟨fun i lo=>h i (by omega),h _ (Nat.le_refl _)⟩

theorem actual_pass (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m k : Nat) (age : k≤m+1) (h : Agrees x (m+1)) : gate x m k=true :=
  (pass_iff _ _ _).mpr (fun i hi=>Rule30DiagonalReturn.white x ux seed m i (by omega) h)

theorem period (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (k m : Nat) : gate x (m+2^(2*k)) k=gate x m k := by
  have h(i : Nat)(hi:i≤k) : odd x (m+2^(2*k)) i=odd x m i := by
    unfold odd
    rw [show m+2^(2*k)+i=(m+i)+2^(2*k) by omega]
    apply Rule30FirstWrap.front_prefix_period x ux seed (2*k)
    omega
  cases a:gate x m k
  · cases b:gate x (m+2^(2*k)) k
    · rfl
    · have old:gate x m k=true:=(pass_iff _ _ _).mpr (fun i hi=>(h i hi).symm.trans ((pass_iff _ _ _).mp b i hi))
      exact Bool.noConfusion (a.symm.trans old)
  · exact (pass_iff _ _ _).mpr (fun i hi=>(h i hi).trans ((pass_iff _ _ _).mp a i hi))

def impossible (k d : Nat) : Prop :=
  ∀v:Nat→Bool,v 0=true→∃i,i≤k ∧ (run d (fun _=>false,v)).1 i=true

theorem disjoint (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (k d : Nat) (bad : impossible k d) (m : Nat) (pass : gate x m k=true) : gate x (m+d) k=false := by
  cases h:gate x (m+d) k
  · rfl
  · let v:=even x (m+d)
    have input:same k (fun _=>false,v) (profile x (m+d)):=by
      intro i hi;exact ⟨((pass_iff _ _ _).mp h i hi).symm,rfl⟩
    have output:=Rule30DiagonalReturn.locality k d _ _ input
    rw [Rule30DiagonalReturn.travel x ux seed] at output
    obtain ⟨i,hi,black⟩:=bad v (Rule30DiagonalReturn.edge x ux seed (m+d)).2
    have white:=((output i hi).1).trans ((pass_iff _ _ _).mp pass i hi)
    exact Bool.noConfusion (black.symm.trans white)

private theorem lifted (f : Nat→Bool) (p : Nat) (per : ∀m,f (m+p)=f m) (q m : Nat) : f (m+q*p)=f m := by
  induction q with | zero=>simp | succ q ih=>rw [Nat.succ_mul,←Nat.add_assoc,per,ih]

/-- One forbidden lag divisible by the coarse gate period halves the admissible phase density
at the fine width. The hypothesis involves only the explicit two-track section recurrence. -/
theorem halves (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (k k' d q b : Nat) (ordered : k≤k') (align : d=q*2^(2*k))
    (ratio : 2^(2*k')=b*2^(2*k)) (bad : impossible k' d) :
    2*total (fun m=>weight (gate x m k')) (2^(2*k'))≤b*total (fun m=>weight (gate x m k)) (2^(2*k)) := by
  rw [ratio]
  apply Rule30AlignedLagHalving.half (fun m=>gate x m k) (fun m=>gate x m k') _ _ d
  · intro i;rw [←ratio];exact period x ux seed k' i
  · exact period x ux seed k
  · intro i;rw [align];exact lifted (fun m=>gate x m k) _ (period x ux seed k) q i
  · intro i hi
    exact (pass_iff _ _ _).mpr (fun j hj=>(pass_iff _ _ _).mp hi j (by omega))
  · exact disjoint x ux seed k' d bad

end Rule30AlignedSection
#print axioms Rule30AlignedSection.actual_pass
#print axioms Rule30AlignedSection.period
#print axioms Rule30AlignedSection.disjoint
#print axioms Rule30AlignedSection.halves
