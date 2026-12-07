prelude
import WrapAnchor2097152
import AnchorDiscrepancy

namespace Rule30AnchorPrecision2097152
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (signedSum sign diagonal)

/-- Bound the error of replacing the actual singleton signed sum by the negative raw ring sum. -/
theorem prefix_error (x : Nat → Int → Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (N : Nat) :
    (signedSum (fun t=>sign (x t 0)) N+signedSum (fun t=>sign (diagonal t)) N).natAbs
      ≤ 2*Rule30AnchorDiscrepancy.slots 4194304 N :=
  Rule30AnchorDiscrepancy.discrepancy x ux seed 4194304 (WrapAnchor2097152.only_two_classes x ux seed) N

/-- There are two possible correction slots and signed error at most four per complete period. -/
theorem complete_blocks (x : Nat → Int → Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (b : Nat) :
    (signedSum (fun t=>sign (x t 0)) (b*4194304)+signedSum (fun t=>sign (diagonal t)) (b*4194304)).natAbs ≤ 4*b := by
  have h:=prefix_error x ux seed (b*4194304)
  rw [Rule30AnchorDiscrepancy.slots_blocks 4194304 b (by decide)] at h
  omega

end Rule30AnchorPrecision2097152
#print axioms Rule30AnchorPrecision2097152.prefix_error
#print axioms Rule30AnchorPrecision2097152.complete_blocks
