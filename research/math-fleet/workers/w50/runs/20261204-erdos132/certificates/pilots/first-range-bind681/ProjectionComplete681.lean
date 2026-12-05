module
public import ProjectionUniversal
public import JoinPage8
import ProjectionLightDischarge681
public section
namespace Erdos132.Coverage.ProjectionComplete.R681
open Erdos132.Coverage Erdos132.Coverage.ProjectionUniversal Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem complete681 : Complete JoinPages.P8.d681 := by
  letI : ProjectionLight.R681.Cert := ProjectionLight.R681.verified
  constructor
  · intro y
    change y∈JoinReplay.R681.profiles ∨ Forbidden (graph (extensions false (codes (681 : Id)) 0 y.val 0))
    rw [JoinReplay.R681.parent_code]
    exact ProjectionNumeric.R681.singles y
  · intro x y c hx hy
    change ⟨y,c⟩∈JoinReplay.R681.adjacency x ∨ Forbidden (graph (extensions true (codes (681 : Id)) x.val y.val c))
    rw [JoinReplay.R681.parent_code]
    exact ProjectionNumeric.R681.pairs x y c hx hy
theorem classify_root (t : Triple) : Classified (ambient (codes (681 : Id)) t) :=
  ProjectionFinish.classify (codes JoinPages.P8.d681.root) JoinPages.P8.d681.profiles JoinPages.P8.d681.adjacency JoinPages.P8.d681.words
    complete681.singles complete681.pairs JoinPages.P8.ok681 t
end Erdos132.Coverage.ProjectionComplete.R681
#print axioms Erdos132.Coverage.ProjectionComplete.R681.classify_root
