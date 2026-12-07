module
prelude
public import JointNativeGapSum
public import StructuralUpstream

@[expose] public section
namespace Erdos41.OriginalJointNativeGapSum
open CrossPairProgressions SignedFullGapSlices

/-- The positive native slices of the pair-sum set alone recognize the original multiset condition. -/
theorem iff_slice (A : Set Nat) : NtupleCondition A 3 ↔ JointNativeGapSum.Slice (fun x => x∈A) := by
  constructor
  · intro B
    exact JointNativeGapSum.slice_of_unique ((list_B3_iff_upstream (fun x => x∈A)).mpr B)
  · intro law
    exact (list_B3_iff_upstream (fun x => x∈A)).mp ((JointNativeGapSum.iff_slice _).mpr law)

/-- A native pair-sum displacement in the actual positive gap and unsigned sum sets. -/
theorem mixed (A : Set Nat) (B : NtupleCondition A 3) {a b n : Nat}
    (ha : a∈A) (hb : b∈A) (pos : 0<n) :
    Gap (fun x => x∈A) n ∧ InTwo (fun x => x∈A) (n+a+b) ↔ n+a∈A ∨ n+b∈A :=
  JointNativeGapSum.mixed ((list_B3_iff_upstream (fun x => x∈A)).mpr B) ha hb pos

end Erdos41.OriginalJointNativeGapSum
#print axioms Erdos41.OriginalJointNativeGapSum.iff_slice
#print axioms Erdos41.OriginalJointNativeGapSum.mixed
