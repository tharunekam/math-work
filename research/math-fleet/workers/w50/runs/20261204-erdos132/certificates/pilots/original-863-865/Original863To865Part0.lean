module
public import JoinPage15
public import ProjectionDirectRange
public import ProjectionNumeric863
public import ProjectionNumeric864
public import ProjectionNumeric865
public import ProjectionPage18
public import ProjectionPage19
public import ProjectionPage21
public import ProjectionPage22
public import ProjectionPage3
public import ProjectionPage31
public import ProjectionPage32
public import ProjectionPage33
public import ProjectionPage35
public import ProjectionPage36
public import ProjectionPage37
public import ProjectionPage41
public import ProjectionPage42
public import ProjectionPage43
public import ProjectionPage44
public import ProjectionPage45
public import ProjectionPage46
public import ProjectionPage47
public import ProjectionPage57
public import ProjectionPage60
public import ProjectionPage61
public import ProjectionPage62
public import ProjectionPage64
public import ProjectionPage69
public import ProjectionPage70
public import ProjectionPage71
public import ProjectionPage72
public import ProjectionPage73
public import ProjectionPage75
public import ProjectionPage76
public import ProjectionPage77
public import ProjectionPage78
public import ProjectionPage79
public import ProjectionPage82
public import ProjectionPage83
public import ProjectionPage84
public import ProjectionUniversal
public section
namespace Erdos132.Coverage.ProjectionLight.R863
theorem verified : Cert :=
  ⟨Erdos132.Coverage.ProjectionPages.P21.good35, Erdos132.Coverage.ProjectionPages.P21.good36, Erdos132.Coverage.ProjectionPages.P37.good72, Erdos132.Coverage.ProjectionPages.P45.good96, Erdos132.Coverage.ProjectionPages.P46.good103, Erdos132.Coverage.ProjectionPages.P60.good145, Erdos132.Coverage.ProjectionPages.P60.good146, Erdos132.Coverage.ProjectionPages.P69.good165, Erdos132.Coverage.ProjectionPages.P71.good167, Erdos132.Coverage.ProjectionPages.P72.good168, Erdos132.Coverage.ProjectionPages.P73.good169, Erdos132.Coverage.ProjectionPages.P76.good172, Erdos132.Coverage.ProjectionPages.P78.good174, Erdos132.Coverage.ProjectionPages.P79.good175, Erdos132.Coverage.ProjectionPages.P82.good178, Erdos132.Coverage.ProjectionPages.P83.good179, Erdos132.Coverage.ProjectionPages.P84.good180⟩
end Erdos132.Coverage.ProjectionLight.R863
#print axioms Erdos132.Coverage.ProjectionLight.R863.verified

namespace Erdos132.Coverage.ProjectionComplete.R863
open Erdos132.Coverage Erdos132.Coverage.ProjectionUniversal Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem complete863 : Complete JoinPages.P15.d863 := by
  letI : ProjectionLight.R863.Cert := ProjectionLight.R863.verified
  constructor
  · intro y
    change y∈JoinReplay.R863.profiles ∨ Forbidden (graph (extensions false (codes (863 : Id)) 0 y.val 0))
    rw [JoinReplay.R863.parent_code]
    exact ProjectionNumeric.R863.singles y
  · intro x y c hx hy
    change ⟨y,c⟩∈JoinReplay.R863.adjacency x ∨ Forbidden (graph (extensions true (codes (863 : Id)) x.val y.val c))
    rw [JoinReplay.R863.parent_code]
    exact ProjectionNumeric.R863.pairs x y c hx hy
theorem classify_root (t : Triple) : Classified (ambient (codes (863 : Id)) t) :=
  ProjectionFinish.classify (codes JoinPages.P15.d863.root) JoinPages.P15.d863.profiles JoinPages.P15.d863.adjacency JoinPages.P15.d863.words
    complete863.singles complete863.pairs JoinPages.P15.ok863 t
end Erdos132.Coverage.ProjectionComplete.R863
#print axioms Erdos132.Coverage.ProjectionComplete.R863.classify_root

namespace Erdos132.Coverage.ProjectionLight.R864
theorem verified : Cert :=
  ⟨Erdos132.Coverage.ProjectionPages.P3.good7, Erdos132.Coverage.ProjectionPages.P18.good30, Erdos132.Coverage.ProjectionPages.P19.good31, Erdos132.Coverage.ProjectionPages.P19.good32, Erdos132.Coverage.ProjectionPages.P21.good36, Erdos132.Coverage.ProjectionPages.P22.good37, Erdos132.Coverage.ProjectionPages.P22.good38, Erdos132.Coverage.ProjectionPages.P31.good56, Erdos132.Coverage.ProjectionPages.P31.good57, Erdos132.Coverage.ProjectionPages.P32.good58, Erdos132.Coverage.ProjectionPages.P32.good59, Erdos132.Coverage.ProjectionPages.P33.good60, Erdos132.Coverage.ProjectionPages.P35.good67, Erdos132.Coverage.ProjectionPages.P36.good68, Erdos132.Coverage.ProjectionPages.P41.good82, Erdos132.Coverage.ProjectionPages.P42.good83, Erdos132.Coverage.ProjectionPages.P42.good84, Erdos132.Coverage.ProjectionPages.P44.good92, Erdos132.Coverage.ProjectionPages.P69.good165, Erdos132.Coverage.ProjectionPages.P71.good167, Erdos132.Coverage.ProjectionPages.P73.good169, Erdos132.Coverage.ProjectionPages.P75.good171, Erdos132.Coverage.ProjectionPages.P77.good173, Erdos132.Coverage.ProjectionPages.P79.good175, Erdos132.Coverage.ProjectionPages.P82.good178, Erdos132.Coverage.ProjectionPages.P83.good179, Erdos132.Coverage.ProjectionPages.P84.good180⟩
end Erdos132.Coverage.ProjectionLight.R864
#print axioms Erdos132.Coverage.ProjectionLight.R864.verified

namespace Erdos132.Coverage.ProjectionComplete.R864
open Erdos132.Coverage Erdos132.Coverage.ProjectionUniversal Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem complete864 : Complete JoinPages.P15.d864 := by
  letI : ProjectionLight.R864.Cert := ProjectionLight.R864.verified
  constructor
  · intro y
    change y∈JoinReplay.R864.profiles ∨ Forbidden (graph (extensions false (codes (864 : Id)) 0 y.val 0))
    rw [JoinReplay.R864.parent_code]
    exact ProjectionNumeric.R864.singles y
  · intro x y c hx hy
    change ⟨y,c⟩∈JoinReplay.R864.adjacency x ∨ Forbidden (graph (extensions true (codes (864 : Id)) x.val y.val c))
    rw [JoinReplay.R864.parent_code]
    exact ProjectionNumeric.R864.pairs x y c hx hy
theorem classify_root (t : Triple) : Classified (ambient (codes (864 : Id)) t) :=
  ProjectionFinish.classify (codes JoinPages.P15.d864.root) JoinPages.P15.d864.profiles JoinPages.P15.d864.adjacency JoinPages.P15.d864.words
    complete864.singles complete864.pairs JoinPages.P15.ok864 t
end Erdos132.Coverage.ProjectionComplete.R864
#print axioms Erdos132.Coverage.ProjectionComplete.R864.classify_root

namespace Erdos132.Coverage.ProjectionLight.R865
theorem verified : Cert :=
  ⟨Erdos132.Coverage.ProjectionPages.P22.good37, Erdos132.Coverage.ProjectionPages.P31.good56, Erdos132.Coverage.ProjectionPages.P35.good67, Erdos132.Coverage.ProjectionPages.P36.good68, Erdos132.Coverage.ProjectionPages.P43.good87, Erdos132.Coverage.ProjectionPages.P45.good96, Erdos132.Coverage.ProjectionPages.P47.good105, Erdos132.Coverage.ProjectionPages.P47.good106, Erdos132.Coverage.ProjectionPages.P57.good135, Erdos132.Coverage.ProjectionPages.P61.good150, Erdos132.Coverage.ProjectionPages.P61.good151, Erdos132.Coverage.ProjectionPages.P62.good153, Erdos132.Coverage.ProjectionPages.P64.good160, Erdos132.Coverage.ProjectionPages.P70.good166, Erdos132.Coverage.ProjectionPages.P72.good168, Erdos132.Coverage.ProjectionPages.P75.good171, Erdos132.Coverage.ProjectionPages.P82.good178, Erdos132.Coverage.ProjectionPages.P83.good179⟩
end Erdos132.Coverage.ProjectionLight.R865
#print axioms Erdos132.Coverage.ProjectionLight.R865.verified

namespace Erdos132.Coverage.ProjectionComplete.R865
open Erdos132.Coverage Erdos132.Coverage.ProjectionUniversal Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem complete865 : Complete JoinPages.P15.d865 := by
  letI : ProjectionLight.R865.Cert := ProjectionLight.R865.verified
  constructor
  · intro y
    change y∈JoinReplay.R865.profiles ∨ Forbidden (graph (extensions false (codes (865 : Id)) 0 y.val 0))
    rw [JoinReplay.R865.parent_code]
    exact ProjectionNumeric.R865.singles y
  · intro x y c hx hy
    change ⟨y,c⟩∈JoinReplay.R865.adjacency x ∨ Forbidden (graph (extensions true (codes (865 : Id)) x.val y.val c))
    rw [JoinReplay.R865.parent_code]
    exact ProjectionNumeric.R865.pairs x y c hx hy
theorem classify_root (t : Triple) : Classified (ambient (codes (865 : Id)) t) :=
  ProjectionFinish.classify (codes JoinPages.P15.d865.root) JoinPages.P15.d865.profiles JoinPages.P15.d865.adjacency JoinPages.P15.d865.words
    complete865.singles complete865.pairs JoinPages.P15.ok865 t
end Erdos132.Coverage.ProjectionComplete.R865
#print axioms Erdos132.Coverage.ProjectionComplete.R865.classify_root

namespace Erdos132.Coverage.Original863To865Part0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 6000
theorem covered : ProjectionDirectRange.InMask 430511045030976729987466066891282825455061542132502730807257462663892344326837223060536290427390522703379481676127750048434412213568435837602449214230358721497318100649052717394791616096043154524076919811484208194193918962178394684087110018749867488563383238656 := (ProjectionDirectRange.union (ProjectionDirectRange.singleton (863 : Catalogue.Id) ProjectionComplete.R863.classify_root) (ProjectionDirectRange.union (ProjectionDirectRange.singleton (864 : Catalogue.Id) ProjectionComplete.R864.classify_root) (ProjectionDirectRange.singleton (865 : Catalogue.Id) ProjectionComplete.R865.classify_root)))
end Erdos132.Coverage.Original863To865Part0
#print axioms Erdos132.Coverage.Original863To865Part0.covered
