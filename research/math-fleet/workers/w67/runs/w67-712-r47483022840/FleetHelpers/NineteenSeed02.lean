import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed02
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 404477922578353938414670914814756133075161583711528284536843118174791368468937031868101080132502608941938138702713090682977272361566713987698465720250844111565342118628930859347329655995473676595908085929747712751433053640176597191610515065020356
def m0 : List Pair := [(0,16),(1,14),(2,13),(3,12),(4,5),(6,15),(7,11),(8,10),(9,17)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,15),(1,13),(2,14),(3,8),(4,16),(5,12),(6,11),(7,9),(10,17)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,14),(1,12),(2,11),(3,7),(4,15),(5,13),(6,10),(8,9),(16,17)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,13),(1,11),(2,12),(3,6),(4,9),(5,14),(7,10),(8,16),(15,17)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,12),(1,10),(2,8),(3,4),(5,11),(6,9),(7,16),(13,17),(14,15)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,10),(1,8),(2,4),(3,14),(5,9),(6,16),(7,12),(11,17),(13,15)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,9),(1,4),(2,7),(3,11),(5,10),(6,12),(8,15),(13,16),(14,17)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,11),(1,10),(2,6),(3,13),(4,5),(7,15),(8,9),(12,17),(14,16)]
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
end FleetHelpers.NineteenSeed02
