import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed15
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 6257750025523071120301576799013137980099777671642678755039922115956055476159118951082516717119574787959334630671994027002143445021594045174908768130798978142670146142980055369387869725839365031104926899848872732525004011668086402584460394369
def m0 : List Pair := [(0,13),(1,12),(2,8),(3,17),(4,16),(5,15),(6,11),(7,10),(9,14)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,12),(1,13),(2,7),(3,16),(4,17),(5,11),(6,10),(8,14),(9,15)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,11),(1,10),(2,6),(3,15),(4,14),(5,13),(7,12),(8,17),(9,16)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,10),(1,11),(2,5),(3,14),(4,15),(6,13),(7,9),(8,16),(12,17)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,9),(1,8),(2,4),(3,13),(5,17),(6,16),(7,11),(10,15),(12,14)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,8),(1,9),(2,3),(4,13),(5,16),(6,12),(7,17),(10,14),(11,15)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,7),(1,2),(3,12),(4,11),(5,14),(6,9),(8,15),(10,17),(13,16)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,8),(1,2),(3,11),(4,12),(5,10),(6,15),(7,16),(9,17),(13,14)]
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
end FleetHelpers.NineteenSeed15
