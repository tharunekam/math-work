prelude
import SectionDensity
import RingSignedPrefix

namespace Rule30SectionBalance
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (signedSum sign errorTerm diagonal clearRay)
open Rule30WrapPhase (weight total)
open Rule30SectionDensity (correct unboundedObstructions)

def errorMass (n : Nat) := total (fun j=>(errorTerm j).natAbs) n

private theorem mass_mono (a b : Nat) (le : a≤b) : errorMass a≤errorMass b := by
  induction b with
  | zero=>
    have z:a=0:=by omega
    subst a
    exact Nat.le_refl _
  | succ b ih=>
    by_cases eq:a=b+1
    · subst a;exact Nat.le_refl _
    · have h:=ih (by omega)
      exact Nat.le_trans h (Nat.le_add_right _ _)

private theorem odd_zero (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m : Nat) : errorTerm (2*m+1)=0 := by
  have odd:=Rule30FirstWrap.odd_first_wrap x ux seed (2*m+1) (by omega)
  have clear:clearRay (2*m+1)=false:=by
    cases h:clearRay (2*m+1)
    · rfl
    · exact False.elim (odd ((Rule30FirstWrap.finite_ring_criterion x ux seed _ (by omega)).mpr
        ((Rule30FirstWrap.clearRay_iff _).mp h)))
  simp [errorTerm,clear]

private theorem even_mass (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m : Nat) : (errorTerm (2*(m+1))).natAbs=weight (correct x m) := by
  have eq : Rule30PairedRecords.Agrees x (m+1) ↔ clearRay (2*(m+1))=true := by
    rw [Rule30FirstWrap.clearRay_iff]; exact Rule30FirstWrap.finite_ring_criterion x ux seed _ (by omega)
  have co:correct x m=clearRay (2*(m+1)):=by
    cases h:correct x m
    · cases u:clearRay (2*(m+1))
      · rfl
      · have z:correct x m=true:=beq_iff_eq.mpr (eq.mpr u)
        exact Bool.noConfusion (h.symm.trans z)
    · exact (eq.mp (beq_iff_eq.mp h)).symm
  rw [co]
  simp only [errorTerm,if_neg (show 2*(m+1)≠0 by omega)]
  cases clearRay (2*(m+1)) <;> cases diagonal (2*(m+1)) <;> decide

/-- The absolute mass on the first 2m+1 full circumferences equals the genuine
agreement count at positive half-sizes 1 through m, including both endpoints. -/
theorem exact_mass (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m : Nat) : errorMass (2*m+1)=total (fun j=>weight (correct x j)) m := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    change errorMass (2*m+1)+(errorTerm (2*m+1)).natAbs+(errorTerm (2*(m+1))).natAbs=_
    rw [ih,odd_zero x ux seed,even_mass x ux seed]
    rfl

def balanced (f : Nat→Int) : Prop := ∀k,∃cut,∀N,cut≤N→k*(signedSum f N).natAbs≤N

private theorem error_le (N : Nat) : (signedSum errorTerm N).natAbs≤errorMass N := by
  induction N with
  | zero=>exact Nat.zero_le _
  | succ N ih=>exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right ih _)

private theorem eqv {F G : Nat→Int} {C : Nat→Nat}
    (small : ∀k:Nat,∃cut,∀N,cut≤N→k*C N≤N)
    (close : ∀N,(signedSum F N+signedSum G N).natAbs≤2*C N) :
    balanced F → balanced G := by
  intro h k
  obtain ⟨a,aa⟩:=small (4*k)
  obtain ⟨b,bb⟩:=h (2*k)
  refine ⟨max a b,?_⟩
  intro N age
  have A:=aa N (by omega)
  have B:=bb N (by omega)
  have spread: (signedSum G N).natAbs≤2*C N+(signedSum F N).natAbs := by
    have id:signedSum G N=(signedSum F N+signedSum G N)+(-signedSum F N):=by omega
    calc _= ((signedSum F N+signedSum G N)+(-signedSum F N)).natAbs:=congrArg Int.natAbs id
         _≤_:=Int.natAbs_add_le _ _
         _≤_:=by rw [Int.natAbs_neg]; exact Nat.add_le_add_right (close N) _
  have times:=Nat.mul_le_mul_left (2*k) spread
  rw [Nat.mul_add,←Nat.mul_assoc (2*k) 2,show 2*k*2=4*k by omega] at times
  simp only [Nat.mul_assoc] at times A B
  omega

/-- Under the all-input aligned-lag premise, the original signed center average
vanishes exactly when the uncorrected cyclic diagonal signed average vanishes. -/
theorem ring_iff (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (obs : unboundedObstructions) :
    balanced (fun n=>sign (x n 0)) ↔ balanced (fun n=>sign (diagonal n)) := by
  let C:=fun n=>total (fun j=>weight (correct x j)) n
  have small:=Rule30SectionDensity.density_zero x ux seed obs
  have close (N : Nat) :
      (signedSum (fun n=>sign (x n 0)) N+signedSum (fun n=>sign (diagonal n)) N).natAbs≤2*C N := by
    rw [Rule30FirstWrap.signed_prefix x ux seed,Int.sub_add_cancel,Int.natAbs_mul]
    have h:=Nat.le_trans (error_le N) (mass_mono N (2*N+1) (by omega))
    rw [exact_mass x ux seed] at h
    exact Nat.mul_le_mul_left 2 h
  exact ⟨eqv small close,eqv small (fun N=>by rw [Int.add_comm];exact close N)⟩

end Rule30SectionBalance
#print axioms Rule30SectionBalance.exact_mass
#print axioms Rule30SectionBalance.ring_iff
