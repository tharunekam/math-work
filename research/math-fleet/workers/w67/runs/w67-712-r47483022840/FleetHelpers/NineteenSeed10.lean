import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed10
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 94944391059669911343730265859665744104795668934237443222352579947636049312927716751600501819592469541448132754613653703838549294534588477346787611461973824756897006941135170147322143344869969840936625183118287126368015831600006473438411101163034
def m0 : List Pair := [(0,15),(1,14),(2,13),(3,10),(4,12),(5,9),(6,8),(7,17),(11,16)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,14),(1,15),(2,12),(3,9),(4,13),(5,8),(6,10),(7,16),(11,17)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,13),(1,12),(2,15),(3,7),(4,11),(5,14),(6,9),(8,17),(10,16)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,12),(1,13),(2,11),(3,15),(4,7),(5,10),(6,14),(8,16),(9,17)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,11),(1,7),(2,14),(3,8),(4,6),(5,15),(9,16),(10,13),(12,17)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,10),(1,6),(2,7),(3,14),(4,5),(8,13),(9,11),(12,16),(15,17)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,7),(1,11),(2,5),(3,4),(6,15),(8,12),(9,13),(10,17),(14,16)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,9),(1,5),(2,6),(3,15),(4,7),(8,11),(10,12),(13,16),(14,17)]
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
end FleetHelpers.NineteenSeed10
