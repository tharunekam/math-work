import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed13
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 3039832717171791033056188610877355228654041828377715045696784374976498945654026139415779460218486142002611114079316474063979852069538679046895257174466207882979313213850496337846441809154885128683159099902073632631333594547361802205406819195006
def m0 : List Pair := [(0,14),(1,13),(2,8),(3,12),(4,11),(5,17),(6,16),(7,10),(9,15)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,13),(1,14),(2,7),(3,11),(4,12),(5,16),(6,17),(8,9),(10,15)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,12),(1,8),(2,14),(3,13),(4,10),(5,15),(6,11),(7,17),(9,16)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,11),(1,7),(2,13),(3,14),(4,9),(5,12),(6,15),(8,17),(10,16)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,10),(1,6),(2,5),(3,9),(4,14),(7,16),(8,12),(11,17),(13,15)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,9),(1,5),(2,6),(3,10),(4,13),(7,15),(8,11),(12,17),(14,16)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,8),(1,4),(2,3),(5,11),(6,12),(7,9),(10,17),(13,16),(14,15)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,14),(1,3),(2,4),(5,10),(6,9),(7,12),(8,16),(11,15),(13,17)]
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
end FleetHelpers.NineteenSeed13
