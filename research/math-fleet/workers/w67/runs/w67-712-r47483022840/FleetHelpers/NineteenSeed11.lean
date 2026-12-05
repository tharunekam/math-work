import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed11
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 22197409782551135505926262620156031869707002535567539217288305181580222369497860988863070478310748580394977024150049250286483108396775599870130442303966808460454276140680092382096172740954370448711469977814741927437439783808679825558591793827568
def m0 : List Pair := [(0,17),(1,16),(2,15),(3,13),(4,12),(5,9),(6,14),(7,11),(8,10)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,16),(1,17),(2,13),(3,15),(4,11),(5,8),(6,12),(7,14),(9,10)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,15),(1,14),(2,17),(3,12),(4,9),(5,7),(6,11),(8,16),(10,13)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,14),(1,15),(2,16),(3,9),(4,8),(5,13),(6,17),(7,12),(10,11)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,13),(1,10),(2,12),(3,17),(4,7),(5,11),(6,16),(8,15),(9,14)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,12),(1,5),(2,11),(3,8),(4,6),(7,16),(9,15),(10,17),(13,14)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,11),(1,17),(2,9),(3,16),(4,13),(5,6),(7,15),(8,14),(10,12)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,14),(1,4),(2,8),(3,11),(5,12),(6,15),(7,17),(9,16),(10,13)]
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
end FleetHelpers.NineteenSeed11
