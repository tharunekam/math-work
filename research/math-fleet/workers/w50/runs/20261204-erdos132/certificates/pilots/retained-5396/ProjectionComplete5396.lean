module
public import ProjectionUniversal
public import JoinPage235
import ProjectionLightDischarge5396
public section
namespace Erdos132.Coverage.ProjectionComplete.R5396
open Erdos132.Coverage Erdos132.Coverage.ProjectionUniversal Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem complete5396 : Complete JoinPages.P235.d5396 := by
  letI : ProjectionLight.R5396.Cert := ProjectionLight.R5396.verified
  constructor
  · intro y
    change y∈JoinReplay.R5396.profiles ∨ Forbidden (graph (extensions false (codes (5396 : Id)) 0 y.val 0))
    rw [JoinReplay.R5396.parent_code]
    exact ProjectionNumeric.R5396.singles y
  · intro x y c hx hy
    change ⟨y,c⟩∈JoinReplay.R5396.adjacency x ∨ Forbidden (graph (extensions true (codes (5396 : Id)) x.val y.val c))
    rw [JoinReplay.R5396.parent_code]
    exact ProjectionNumeric.R5396.pairs x y c hx hy
theorem classify_root (t : Triple) : Classified (ambient (codes (5396 : Id)) t) :=
  ProjectionFinish.classify (codes JoinPages.P235.d5396.root) JoinPages.P235.d5396.profiles JoinPages.P235.d5396.adjacency JoinPages.P235.d5396.words
    complete5396.singles complete5396.pairs JoinPages.P235.ok5396 t
end Erdos132.Coverage.ProjectionComplete.R5396
#print axioms Erdos132.Coverage.ProjectionComplete.R5396.classify_root
