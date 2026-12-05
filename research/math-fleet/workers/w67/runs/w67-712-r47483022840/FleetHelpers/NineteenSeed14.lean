import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed14
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 426752529426822011454503442331812736388891927674870495431615166859992504674880870956460367618484792230880966143870008674358073781225843071569250902825551906873700122623538262621272340401292045124001928254979305250622645334760626794123816273919
def m0 : List Pair := [(0,12),(1,17),(2,16),(3,15),(4,11),(5,10),(6,9),(7,14),(8,13)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,11),(1,16),(2,17),(3,14),(4,12),(5,9),(6,10),(7,13),(8,15)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,10),(1,15),(2,14),(3,17),(4,9),(5,12),(6,8),(7,16),(11,13)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,9),(1,14),(2,15),(3,16),(4,10),(5,11),(6,7),(8,17),(12,13)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,8),(1,13),(2,12),(3,11),(4,17),(5,7),(6,16),(9,15),(10,14)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,7),(1,12),(2,13),(3,10),(4,16),(5,15),(6,11),(8,14),(9,17)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,6),(1,11),(2,10),(3,13),(4,15),(5,8),(7,17),(9,16),(12,14)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,5),(1,10),(2,11),(3,12),(4,14),(6,17),(7,15),(8,16),(9,13)]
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
end FleetHelpers.NineteenSeed14
