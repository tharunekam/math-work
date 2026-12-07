prelude
import WrapAnchor262144
import AnchorDiscrepancy

namespace Rule30AnchorPrecision262144
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (signedSum sign diagonal)

/-- Bound the error of replacing the actual singleton signed sum by the negative raw ring sum. -/
theorem prefix_error (x : Nat → Int → Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (N : Nat) :
    (signedSum (fun t=>sign (x t 0)) N+signedSum (fun t=>sign (diagonal t)) N).natAbs
      ≤ 2*Rule30AnchorDiscrepancy.slots 524288 N :=
  Rule30AnchorDiscrepancy.discrepancy x ux seed 524288 (WrapAnchor262144.only_two_classes x ux seed) N

/-- There are two possible correction slots and signed error at most four per complete period. -/
theorem complete_blocks (x : Nat → Int → Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (b : Nat) :
    (signedSum (fun t=>sign (x t 0)) (b*524288)+signedSum (fun t=>sign (diagonal t)) (b*524288)).natAbs ≤ 4*b := by
  have h:=prefix_error x ux seed (b*524288)
  rw [Rule30AnchorDiscrepancy.slots_blocks 524288 b (by decide)] at h
  omega

end Rule30AnchorPrecision262144
#print axioms Rule30AnchorPrecision262144.prefix_error
#print axioms Rule30AnchorPrecision262144.complete_blocks
