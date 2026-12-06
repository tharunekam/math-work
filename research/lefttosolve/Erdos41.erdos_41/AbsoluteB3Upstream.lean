module

public import StructuralUpstream
public import AbsoluteB3Criterion

@[expose] public section
namespace Erdos41.AbsoluteB3Upstream
open Set

/-- The source multiset predicate, including every repeated summand,
is equivalent to the explicit 26-pattern avoidance condition. -/
theorem triple_iff (A : Set ℕ) :
    NtupleCondition A 3 ↔ ¬ AbsoluteB3Obstructions.Forbidden (fun x => x∈A) :=
  (list_B3_iff_upstream (fun x => x∈A)).symm.trans
    (AbsoluteB3Criterion.iff_avoids (fun x => x∈A))

/-- Exact transfer of the full open statement to fixed ordered
affine-invariant equations, retaining its infinitude and filter liminf. -/
theorem root_iff :
    (∀A : Set ℕ,NtupleCondition A 3 → A.Infinite →
      Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0) ↔
    (∀A : Set ℕ,(¬ AbsoluteB3Obstructions.Forbidden (fun x => x∈A)) → A.Infinite →
      Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0) := by
  exact ⟨fun h A avoid => h A ((triple_iff A).mpr avoid),
    fun h A good => h A ((triple_iff A).mp good)⟩

end Erdos41.AbsoluteB3Upstream
#print axioms Erdos41.AbsoluteB3Upstream.triple_iff
#print axioms Erdos41.AbsoluteB3Upstream.root_iff
