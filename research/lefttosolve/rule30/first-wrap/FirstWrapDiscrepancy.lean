prelude
import Wrap4096

namespace Rule30FirstWrapDiscrepancy
open Rule30FirstWrap (errorTerm signedSum sign diagonal)
open Rule30PairSeparation (RuleLaw)

/-- Count the two allowed full-size congruence classes in [0,N). -/
def slots (N:Nat) := 2*(N/8192)+(if 0<N%8192 then 1 else 0)+(if 8<N%8192 then 1 else 0)

private theorem grows (N:Nat) :
    slots (N+1)=slots N+(if N%8192=0 ∨ N%8192=8 then 1 else 0) := by
  unfold slots
  split <;> split <;> split <;> split <;> split <;> omega

private theorem single_bound (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (n:Nat) : (errorTerm n).natAbs≤(if n%8192=0 ∨ n%8192=8 then 1 else 0) := by
  by_cases nz:n=0
  · subst n; decide +kernel
  · by_cases yes:Rule30FirstWrap.clearRay n=true
    · have eq:=(Rule30FirstWrap.finite_ring_criterion x ux seed n (by omega)).mpr
        ((Rule30FirstWrap.clearRay_iff _).mp yes)
      have allowed:=Wrap4096.only_two_classes x ux seed n (by omega) eq
      rw [if_pos allowed,errorTerm,if_neg nz,if_pos yes,sign]
      split <;> decide
    · simp [errorTerm,nz,yes]

theorem error_prefix (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (N:Nat) : (signedSum errorTerm N).natAbs≤slots N := by
  induction N with
  | zero=>exact Nat.zero_le _
  | succ N ih=>
    rw [signedSum,grows]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih (single_bound x ux seed N))

/-- At every prefix length, the two signed discrepancies are opposite up to twice
the number of allowed first-wrap correction slots. -/
theorem singleton_ring_discrepancy (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (N:Nat) : (signedSum (fun t=>sign (x t 0)) N+signedSum (fun t=>sign (diagonal t)) N).natAbs≤2*slots N := by
  rw [Rule30FirstWrap.signed_prefix x ux seed,Int.sub_add_cancel,Int.natAbs_mul]
  exact Nat.mul_le_mul_left 2 (error_prefix x ux seed N)

/-- On a whole number of screen periods, the unnormalized discrepancy error is at most 4 per period. -/
theorem complete_blocks (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (q:Nat) : (signedSum (fun t=>sign (x t 0)) (8192*q)+
      signedSum (fun t=>sign (diagonal t)) (8192*q)).natAbs≤4*q := by
  apply Nat.le_trans (singleton_ring_discrepancy x ux seed (8192*q))
  unfold slots
  rw [Nat.mul_div_cancel_left q (by decide:0<8192),Nat.mul_mod_right]
  simp only [if_neg (by decide : ¬(0:Nat)<0),if_neg (by decide : ¬(8:Nat)<0),Nat.add_zero]; omega

end Rule30FirstWrapDiscrepancy
#print axioms Rule30FirstWrapDiscrepancy.error_prefix
#print axioms Rule30FirstWrapDiscrepancy.singleton_ring_discrepancy
#print axioms Rule30FirstWrapDiscrepancy.complete_blocks
