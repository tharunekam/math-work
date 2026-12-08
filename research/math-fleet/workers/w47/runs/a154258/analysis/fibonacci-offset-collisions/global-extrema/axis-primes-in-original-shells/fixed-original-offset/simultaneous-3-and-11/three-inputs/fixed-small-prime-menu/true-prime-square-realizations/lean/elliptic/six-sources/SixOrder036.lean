import ElementaryOrder
import SixOrder001
import SixOrder004
import SixOrder029
import SixOrder033
import SixOrder034
import SixOrder035

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_36057657339201451 : Nat.Prime 36057657339201451 := by
  apply prime_from_factor_list (F:=5818113150) (w:=10591571915708148) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,5,5,17,1087,2099] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_1087
    · exact prime_2099
  · exact power_one (lowBits 35 5818113150) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 36057657339201451, ((10591571915708148 : ZMod 36057657339201451)^(5818113150/2)-1)*v=1 :=
      unit_check 36057657339201451 10591571915708148 (5818113150/2) 18028828669600725 (lowBits 35 (5818113150/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 36057657339201451, ((10591571915708148 : ZMod 36057657339201451)^(5818113150/3)-1)*v=1 :=
      unit_check 36057657339201451 10591571915708148 (5818113150/3) 12395698833082872 (lowBits 35 (5818113150/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 36057657339201451, ((10591571915708148 : ZMod 36057657339201451)^(5818113150/5)-1)*v=1 :=
      unit_check 36057657339201451 10591571915708148 (5818113150/5) 3891154389233076 (lowBits 35 (5818113150/5)) (by decide +kernel) (by decide +kernel)
    have check_17 : ∃ v : ZMod 36057657339201451, ((10591571915708148 : ZMod 36057657339201451)^(5818113150/17)-1)*v=1 :=
      unit_check 36057657339201451 10591571915708148 (5818113150/17) 15277365425055507 (lowBits 35 (5818113150/17)) (by decide +kernel) (by decide +kernel)
    have check_1087 : ∃ v : ZMod 36057657339201451, ((10591571915708148 : ZMod 36057657339201451)^(5818113150/1087)-1)*v=1 :=
      unit_check 36057657339201451 10591571915708148 (5818113150/1087) 4060821310215045 (lowBits 35 (5818113150/1087)) (by decide +kernel) (by decide +kernel)
    have check_2099 : ∃ v : ZMod 36057657339201451, ((10591571915708148 : ZMod 36057657339201451)^(5818113150/2099)-1)*v=1 :=
      unit_check 36057657339201451 10591571915708148 (5818113150/2099) 12871662593664836 (lowBits 35 (5818113150/2099)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_5
    · exact check_17
    · exact check_1087
    · exact check_2099

#print axioms prime_36057657339201451
end A154258.SixPrimeGraph
