prelude
import CyclicAnchors

namespace Rule30AnchorDiscrepancy
open Rule30WrapPhase (total)
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (errorTerm signedSum sign diagonal)

def slots (period n : Nat) : Nat :=
  total (fun i => if i%period=0 ∨ i%period=8 then 1 else 0) n

private theorem split_sum (f : Nat → Nat) (a b : Nat) :
    total f (a+b)=total f a+total (fun j=>f (a+j)) b := by
  induction b with
  | zero => simp [total]
  | succ b ih => rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

private theorem same (f g : Nat→Nat) (a : Nat) (eq : ∀i,i<a→f i=g i) : total f a=total g a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [total,total,eq a (by omega),ih (fun i hi=>eq i (by omega))]

private theorem zeroes (a : Nat) : total (fun _=>0) a=0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [total,ih]

/-- There are exactly two admissible residues in a whole period exceeding eight. -/
theorem slots_one (p : Nat) (big : 8<p) : slots p p=2 := by
  let f : Nat→Nat:=fun i=>if i=0 ∨ i=8 then 1 else 0
  change total _ p=2
  rw [same _ f p (fun i hi=>by rw [Nat.mod_eq_of_lt hi])]
  have split:p=9+(p-9):=by omega
  rw [split,split_sum]
  have initial:total f 9=2:=by decide +kernel
  have tail:total (fun i=>f (9+i)) (p-9)=0 := by
    rw [same _ (fun _=>0) _ (fun i _=>by dsimp [f];rw [if_neg];omega),zeroes]
  rw [initial,tail]

theorem slots_blocks (p q : Nat) (big : 8<p) : slots p (q*p)=2*q := by
  induction q with
  | zero=>simp [slots,total]
  | succ q ih=>
    rw [Nat.succ_mul,slots,split_sum]
    have eq (i : Nat) : ((q*p+i)%p)=i%p := by rw [Nat.mul_comm q p,Nat.mul_add_mod_self_left]
    simp only [eq]
    change slots p (q*p)+slots p p=2*(q+1)
    rw [ih,slots_one p big];omega

/-- Any two-class exclusion for the genuine ring controls every center/ring discrepancy prefix. -/
theorem discrepancy (x : Nat → Int → Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (p : Nat) (classify : ∀n,0<n→x n 0=Rule30RingCount.ringRow (Rule30FirstWrap.singleWord n) n 0→
      n%p=0 ∨ n%p=8) (N : Nat) :
    (signedSum (fun t=>sign (x t 0)) N+signedSum (fun t=>sign (diagonal t)) N).natAbs≤2*slots p N := by
  have single (n : Nat) : (errorTerm n).natAbs≤(if n%p=0 ∨ n%p=8 then 1 else 0) := by
    by_cases nz:n=0
    · subst n;simp [errorTerm]
    · by_cases yes:Rule30FirstWrap.clearRay n=true
      · have eq:=(Rule30FirstWrap.finite_ring_criterion x ux seed n (by omega)).mpr
          ((Rule30FirstWrap.clearRay_iff _).mp yes)
        rw [if_pos (classify n (by omega) eq),errorTerm,if_neg nz,if_pos yes,sign]
        split <;> decide
      · simp [errorTerm,nz,yes]
  have err : (signedSum errorTerm N).natAbs≤slots p N := by
    induction N with
    | zero=>exact Nat.zero_le _
    | succ N ih=>exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih (single N))
  rw [Rule30FirstWrap.signed_prefix x ux seed,Int.sub_add_cancel,Int.natAbs_mul]
  exact Nat.mul_le_mul_left 2 err

end Rule30AnchorDiscrepancy
#print axioms Rule30AnchorDiscrepancy.slots_one
#print axioms Rule30AnchorDiscrepancy.slots_blocks
#print axioms Rule30AnchorDiscrepancy.discrepancy
