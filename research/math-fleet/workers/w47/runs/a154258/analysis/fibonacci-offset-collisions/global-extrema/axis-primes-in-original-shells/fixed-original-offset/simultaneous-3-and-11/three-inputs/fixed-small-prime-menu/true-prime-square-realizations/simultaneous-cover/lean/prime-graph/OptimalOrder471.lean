import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder470

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_888072457 : Nat.Prime 888072457 := by
  apply prime_from_factor_list (F:=888072456) (w:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,3,37003019] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37003019
  · exact power_one (lowBits 32 888072456) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 888072457, ((7 : ZMod 888072457)^(888072456/2)-1)*v=1 :=
      unit_check 888072457 7 (888072456/2) 444036228 (lowBits 32 (888072456/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 888072457, ((7 : ZMod 888072457)^(888072456/3)-1)*v=1 :=
      unit_check 888072457 7 (888072456/3) 775746482 (lowBits 32 (888072456/3)) (by decide +kernel) (by decide +kernel)
    have check_37003019 : ∃ v : ZMod 888072457, ((7 : ZMod 888072457)^(888072456/37003019)-1)*v=1 :=
      unit_check 888072457 7 (888072456/37003019) 852606605 (lowBits 32 (888072456/37003019)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_37003019

#print axioms prime_888072457
end A154258.OptimalPrimeGraph
