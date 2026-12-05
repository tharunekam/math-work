module
public import ProjectionDescentIndex
public section
namespace Erdos132.Coverage.ProjectionMixedIndex

open Erdos132.Coverage.Catalogue Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.ProjectionDescentIndex Erdos132.Coverage.TriangleJoin

/-- A fully classified root can be combined with checked decreasing-root steps
in the same well-founded index. -/
theorem of_direct (r : Id) (done : ∀ t : Triple, Classified (ambient (codes r) t)) :
    checkedRoot r :=
  fun t => Or.inl (done t)

end Erdos132.Coverage.ProjectionMixedIndex
#print axioms Erdos132.Coverage.ProjectionMixedIndex.of_direct
