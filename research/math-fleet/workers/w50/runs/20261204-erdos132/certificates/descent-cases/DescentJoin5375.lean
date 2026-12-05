module
public import TriangleOutcomes
public import ReducedExcluded
public section
namespace Erdos132.Coverage.DescentJoin.R5375
open Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.TriangleOutcomes
set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev Parent := 1059194896
theorem parent_code : codes (5375 : Id) = Parent := by decide
@[expose] def profiles : List Profile := [305, 1037]
@[expose] def adjacency (p : Profile) : List Edge := match p.val with
  | 305 => [⟨1037, 1⟩]
  | 1037 => [⟨305, 1⟩]
  | _ => []
@[expose] def listed : List Triple := []
@[expose] def words : List Nat := []
theorem full_join : triangles profiles adjacency = listed := by rfl
theorem checked : verifyList (check Parent excluded) (triangles profiles adjacency) words = true := by
  rw [full_join]
  exact rfl
end Erdos132.Coverage.DescentJoin.R5375
#print axioms Erdos132.Coverage.DescentJoin.R5375.checked
