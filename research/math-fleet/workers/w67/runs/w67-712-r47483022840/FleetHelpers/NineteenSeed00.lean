import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed00
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 408916485514405891229280409572309466843990147363672741908718854548207422034591232120521880957149397967356636023381286070181925198741396733993033580491705142587110260071597077410200825107057844935688238718453674087154677669005099060929955262
def m0 : List Pair := [(0,17),(1,15),(2,14),(3,13),(4,16),(5,7),(6,12),(8,10),(9,11)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,16),(1,14),(2,13),(3,17),(4,11),(5,6),(7,12),(8,9),(10,15)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,15),(1,13),(2,12),(3,16),(4,7),(5,8),(6,17),(9,14),(10,11)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,14),(1,12),(2,15),(3,8),(4,6),(5,11),(7,13),(9,17),(10,16)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,13),(1,10),(2,9),(3,15),(4,8),(5,17),(6,16),(7,14),(11,12)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,12),(1,9),(2,10),(3,11),(4,17),(5,16),(6,14),(7,15),(8,13)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,11),(1,5),(2,4),(3,14),(6,13),(7,16),(8,12),(9,15),(10,17)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,13),(1,4),(2,5),(3,11),(6,15),(7,17),(8,12),(9,16),(10,14)]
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
end FleetHelpers.NineteenSeed00
