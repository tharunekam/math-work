import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed09
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 95157975591726010875951296222697229225562530570215066625138586310056449162379227205970355942866145823579258908992717414529495666240260859866721890315308045241757073652677863105687756607028801023302287855351511669406544019622155473655656216594403
def m0 : List Pair := [(0,15),(1,14),(2,13),(3,12),(4,11),(5,10),(6,9),(7,17),(8,16)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,14),(1,15),(2,12),(3,13),(4,10),(5,11),(6,8),(7,16),(9,17)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,13),(1,12),(2,15),(3,14),(4,9),(5,8),(6,7),(10,17),(11,16)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,12),(1,13),(2,14),(3,15),(4,8),(5,7),(6,10),(9,16),(11,17)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,11),(1,10),(2,6),(3,5),(4,12),(7,15),(8,17),(9,14),(13,16)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,10),(1,11),(2,5),(3,6),(4,7),(8,15),(9,13),(12,17),(14,16)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,9),(1,6),(2,11),(3,4),(5,12),(7,14),(8,13),(10,16),(15,17)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,8),(1,5),(2,4),(3,10),(6,11),(7,13),(9,15),(12,16),(14,17)]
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
end FleetHelpers.NineteenSeed09
