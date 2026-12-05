import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed08
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 194219301979948594305964961063938966450748456620355320951516538963353212947503011682189840615646182030513960136197069370204970891352919927858864427175886599178613644934710332495286648895384333906196712777208835409017850136366246296454079917191435
def m0 : List Pair := [(0,17),(1,16),(2,15),(3,12),(4,13),(5,9),(6,11),(7,14),(8,10)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,16),(1,17),(2,12),(3,11),(4,15),(5,8),(6,13),(7,10),(9,14)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,15),(1,13),(2,11),(3,9),(4,17),(5,7),(6,16),(8,14),(10,12)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,14),(1,12),(2,13),(3,8),(4,16),(5,11),(6,17),(7,15),(9,10)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,13),(1,11),(2,17),(3,7),(4,10),(5,12),(6,14),(8,16),(9,15)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,12),(1,15),(2,9),(3,13),(4,14),(5,6),(7,16),(8,17),(10,11)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,11),(1,9),(2,8),(3,16),(4,5),(6,15),(7,17),(10,13),(12,14)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,17),(1,8),(2,7),(3,15),(4,14),(5,12),(6,13),(9,16),(10,11)]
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
end FleetHelpers.NineteenSeed08
