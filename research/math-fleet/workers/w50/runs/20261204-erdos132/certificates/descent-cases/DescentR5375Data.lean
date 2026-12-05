module
public import DescentLight5375
public import ProjectionCovered
public import AllProfileColumns
public section
namespace Erdos132.Coverage.DescentRoot.R5375
open Erdos132.Coverage Erdos132.Coverage.ProjectionGroup Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionRegions
open Erdos132.Coverage.ProfileMask Erdos132.Coverage.TriangleJoin Erdos132.Coverage.AllProfileColumns
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
set_option maxRecDepth 16384
@[expose] def original : List Profile := [171,305,1037,1514]
@[expose] def profiles : List Profile := [305,1037]
@[expose] def adjacency (p : Profile) : List Edge := match p.val with
  | 305 => [⟨1037,1⟩]
  | 1037 => [⟨305,1⟩]
  | _ => []
end Erdos132.Coverage.DescentRoot.R5375
