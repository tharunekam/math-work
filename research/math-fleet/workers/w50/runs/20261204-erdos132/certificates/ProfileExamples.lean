module
public import TriangleOutcomes
public import ReducedExcluded
public section
namespace Erdos132.Coverage.ProfileExamples
open Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.Coverage.ProfileMask Erdos132.Coverage.ProfileRules
open Erdos132.Coverage.ReducedExcluded Erdos132.Coverage.TriangleJoin
set_option maxRecDepth 12288
set_option maxHeartbeats 0

abbrev Parent := codes (5359 : Id)
@[expose] def single : Single := ⟨1026820716702466048,521⟩
@[expose] def pair : Pair := ⟨1026820717024378880,4097,4097,0⟩

theorem single_shape : checkSingle Parent excluded single = true := by decide
theorem single_cover : unionMask (singleRegion 1 (fun _ => 0)) [single] = 1 := by decide
theorem pair_shape : checkPair Parent excluded pair = true := by decide
theorem pair_cover : unionMask (atLeft 0 0)
    ([pair].map (pairRegion 1 (fun _ => 148))) = 1 := by decide

@[expose] def adjacency (p : Profile) : List Edge :=
  if p = 148 then [⟨3617,3⟩,⟨3249,2⟩]
  else if p = 3617 then [⟨3249,1⟩] else []

theorem actual_positive_triangle : verifyList (TriangleOutcomes.check Parent excluded)
    (triangles [148] adjacency) [202684201743881620] = true := by decide

end Erdos132.Coverage.ProfileExamples
#print axioms Erdos132.Coverage.ProfileExamples.single_shape
#print axioms Erdos132.Coverage.ProfileExamples.single_cover
#print axioms Erdos132.Coverage.ProfileExamples.pair_shape
#print axioms Erdos132.Coverage.ProfileExamples.pair_cover
#print axioms Erdos132.Coverage.ProfileExamples.actual_positive_triangle
