import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed01
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 404485848743511502196456913908980804146950153827588125073121789981657621338641778090430857201975769396531452717940341265500140578574731099493260386491685457202605123097040409455810076401768844321745601666653824304264678360783815139348729558736888
def m0 : List Pair := [(0,16),(1,14),(2,13),(3,12),(4,8),(5,15),(6,11),(7,10),(9,17)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,15),(1,13),(2,14),(3,11),(4,7),(5,16),(6,12),(8,9),(10,17)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,14),(1,12),(2,11),(3,13),(4,6),(5,10),(7,9),(8,16),(15,17)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,13),(1,11),(2,12),(3,14),(4,5),(6,9),(7,15),(8,10),(16,17)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,12),(1,10),(2,9),(3,8),(4,14),(5,11),(6,15),(7,16),(13,17)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,11),(1,9),(2,10),(3,7),(4,13),(5,12),(6,16),(8,15),(14,17)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,10),(1,8),(2,7),(3,6),(4,12),(5,9),(11,17),(13,16),(14,15)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,9),(1,7),(2,8),(3,5),(4,11),(6,10),(12,17),(13,15),(14,16)]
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
end FleetHelpers.NineteenSeed01
