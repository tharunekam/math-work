module
public import ProjectionUniversal
public import JoinPage225
import ProjectionLightDischarge5360
public section
namespace Erdos132.Coverage.ProjectionComplete.R5360
open Erdos132.Coverage Erdos132.Coverage.ProjectionUniversal Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem complete5360 : Complete JoinPages.P225.d5360 := by
  letI : ProjectionLight.R5360.Cert := ProjectionLight.R5360.verified
  constructor
  · intro y
    change y∈JoinReplay.R5360.profiles ∨ Forbidden (graph (extensions false (codes (5360 : Id)) 0 y.val 0))
    rw [JoinReplay.R5360.parent_code]
    exact ProjectionNumeric.R5360.singles y
  · intro x y c hx hy
    change ⟨y,c⟩∈JoinReplay.R5360.adjacency x ∨ Forbidden (graph (extensions true (codes (5360 : Id)) x.val y.val c))
    rw [JoinReplay.R5360.parent_code]
    exact ProjectionNumeric.R5360.pairs x y c hx hy
theorem classify_root (t : Triple) : Classified (ambient (codes (5360 : Id)) t) :=
  ProjectionFinish.classify (codes JoinPages.P225.d5360.root) JoinPages.P225.d5360.profiles JoinPages.P225.d5360.adjacency JoinPages.P225.d5360.words
    complete5360.singles complete5360.pairs JoinPages.P225.ok5360 t
end Erdos132.Coverage.ProjectionComplete.R5360
#print axioms Erdos132.Coverage.ProjectionComplete.R5360.classify_root
