module
prelude
public import UnfoldedCubicCounting
public import CubicRootLiminf

@[expose] public section
namespace Erdos41.UnfoldedCubicDeadline
open Set

/-- A universal quantitative upper bound for the original normalized counting liminf. -/
theorem real_upper (A : Set Nat) (B : TripleCondition A) (inf : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1 / 3 : ℝ)) ≤
      ((1000000000000000 : ℝ) / 1544247915653983)^(1 / 3 : ℝ) :=
  CubicRootLiminf.bound (fun N => (A ∩ Icc 1 N).ncard) 1544247915653983
    1000000000000000 (by decide) (elliptic_cofinal A B inf)

end Erdos41.UnfoldedCubicDeadline
#print axioms Erdos41.UnfoldedCubicDeadline.real_upper
