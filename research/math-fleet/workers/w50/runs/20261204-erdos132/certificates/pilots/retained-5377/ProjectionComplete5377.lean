module
public import ProjectionUniversal
public import JoinPage231
import ProjectionLightDischarge5377
public section
namespace Erdos132.Coverage.ProjectionComplete.R5377
open Erdos132.Coverage Erdos132.Coverage.ProjectionUniversal Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem complete5377 : Complete JoinPages.P231.d5377 := by
  letI : ProjectionLight.R5377.Cert := ProjectionLight.R5377.verified
  constructor
  · intro y
    change y∈JoinReplay.R5377.profiles ∨ Forbidden (graph (extensions false (codes (5377 : Id)) 0 y.val 0))
    rw [JoinReplay.R5377.parent_code]
    exact ProjectionNumeric.R5377.singles y
  · intro x y c hx hy
    change ⟨y,c⟩∈JoinReplay.R5377.adjacency x ∨ Forbidden (graph (extensions true (codes (5377 : Id)) x.val y.val c))
    rw [JoinReplay.R5377.parent_code]
    exact ProjectionNumeric.R5377.pairs x y c hx hy
theorem classify_root (t : Triple) : Classified (ambient (codes (5377 : Id)) t) :=
  ProjectionFinish.classify (codes JoinPages.P231.d5377.root) JoinPages.P231.d5377.profiles JoinPages.P231.d5377.adjacency JoinPages.P231.d5377.words
    complete5377.singles complete5377.pairs JoinPages.P231.ok5377 t
end Erdos132.Coverage.ProjectionComplete.R5377
#print axioms Erdos132.Coverage.ProjectionComplete.R5377.classify_root
