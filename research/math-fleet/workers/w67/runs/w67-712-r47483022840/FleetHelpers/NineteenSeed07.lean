import FleetHelpers.NineteenMatchingGeometry
namespace FleetHelpers.NineteenSeed07
open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def old : Nat := 217194294279883949823665938370094678673388087112065995519600024216039398122000450854385398942252773435538940447059598117767438720598249657565502785056726324977429489976091717688397125193316618612492727892877129772258755401726134921636104062920672
def m0 : List Pair := [(0,16),(1,15),(2,12),(3,10),(4,8),(5,14),(6,13),(7,11),(9,17)]
theorem valid0 : legalMatching old m0 = true := by decide +kernel
def m1 : List Pair := [(0,15),(1,16),(2,11),(3,9),(4,7),(5,13),(6,14),(8,12),(10,17)]
theorem valid1 : legalMatching old m1 = true := by decide +kernel
def m2 : List Pair := [(0,14),(1,12),(2,16),(3,8),(4,15),(5,10),(6,9),(7,13),(11,17)]
theorem valid2 : legalMatching old m2 = true := by decide +kernel
def m3 : List Pair := [(0,13),(1,11),(2,15),(3,7),(4,16),(5,9),(6,10),(8,14),(12,17)]
theorem valid3 : legalMatching old m3 = true := by decide +kernel
def m4 : List Pair := [(0,12),(1,10),(2,9),(3,16),(4,6),(5,11),(7,14),(8,13),(15,17)]
theorem valid4 : legalMatching old m4 = true := by decide +kernel
def m5 : List Pair := [(0,10),(1,9),(2,8),(3,15),(4,5),(6,11),(7,12),(13,17),(14,16)]
theorem valid5 : legalMatching old m5 = true := by decide +kernel
def m6 : List Pair := [(0,16),(1,7),(2,10),(3,6),(4,9),(5,12),(8,11),(13,15),(14,17)]
theorem valid6 : legalMatching old m6 = true := by decide +kernel
def m7 : List Pair := [(0,11),(1,8),(2,7),(3,5),(4,10),(6,12),(9,17),(13,16),(14,15)]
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
end FleetHelpers.NineteenSeed07
