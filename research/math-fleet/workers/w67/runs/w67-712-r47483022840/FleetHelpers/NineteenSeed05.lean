import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed05
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 317338146021241454663214469675428459482754135142490490881145682164799043870946873885818563685310417825906197845914459748454678363650483334126782634276353223922452089667372055397064626104488188184576822304938215182894801776081012169914615410523649
def m0 : List Pair := [(0,17),(1,16),(2,14),(3,15),(4,8),(5,7),(6,13),(9,12),(10,11)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,16),(1,17),(2,10),(3,13),(4,15),(5,8),(6,14),(7,12),(9,11)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,15),(1,14),(2,17),(3,12),(4,7),(5,6),(8,11),(9,16),(10,13)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,14),(1,10),(2,16),(3,11),(4,6),(5,15),(7,17),(8,12),(9,13)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,13),(1,9),(2,5),(3,8),(4,12),(6,17),(7,11),(10,16),(14,15)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,12),(1,5),(2,3),(4,13),(6,11),(7,16),(8,14),(9,17),(10,15)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,11),(1,3),(2,4),(5,13),(6,16),(7,14),(8,17),(9,15),(10,12)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,16),(1,4),(2,9),(3,7),(5,11),(6,12),(8,13),(10,17),(14,15)]
theorem valid7 : legalMatching old m7 = true := by decide +kernel
def matchings := [m0,m1,m2,m3,m4,m5,m6,m7]
theorem smaller : (pairs.filter (fun e => decide (e ∉ matchings.flatten))).length < 90 := by decide +kernel
theorem blocks (link : Pair → Bool) (d : Nat → Nat) (size : (pairs.filter link).length = 90)
    (total : ((List.range 18).map d).sum = 180)
    (cuts : ∀ e, heavy old e = true → 20 + (if link e then 1 else 0) ≤ d e.1 + d e.2) : False := by
  apply exclude old matchings _ smaller link d size total cuts
  intro es h
  simp only [matchings, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
#print axioms blocks
end FleetHelpers.NineteenSeed05
