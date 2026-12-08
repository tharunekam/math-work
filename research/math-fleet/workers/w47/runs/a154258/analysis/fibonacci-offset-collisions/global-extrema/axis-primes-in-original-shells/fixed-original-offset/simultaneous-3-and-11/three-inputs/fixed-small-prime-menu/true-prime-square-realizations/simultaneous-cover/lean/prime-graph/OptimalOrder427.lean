import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder017
import OptimalOrder421
import OptimalOrder422
import OptimalOrder426

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_9841058909213639608489 : Nat.Prime 9841058909213639608489 := by
  apply prime_from_factor_list (F:=9841058909213639608488) (w:=19) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,3,13,353,443,201701350425881] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_353
    · exact prime_443
    · exact prime_201701350425881
  · exact power_one (lowBits 76 9841058909213639608488) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 9841058909213639608489, ((19 : ZMod 9841058909213639608489)^(9841058909213639608488/2)-1)*v=1 :=
      unit_check 9841058909213639608489 19 (9841058909213639608488/2) 4920529454606819804244 (lowBits 76 (9841058909213639608488/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 9841058909213639608489, ((19 : ZMod 9841058909213639608489)^(9841058909213639608488/3)-1)*v=1 :=
      unit_check 9841058909213639608489 19 (9841058909213639608488/3) 1872375230030473655100 (lowBits 76 (9841058909213639608488/3)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 9841058909213639608489, ((19 : ZMod 9841058909213639608489)^(9841058909213639608488/13)-1)*v=1 :=
      unit_check 9841058909213639608489 19 (9841058909213639608488/13) 7725873207143948166875 (lowBits 76 (9841058909213639608488/13)) (by decide +kernel) (by decide +kernel)
    have check_353 : ∃ v : ZMod 9841058909213639608489, ((19 : ZMod 9841058909213639608489)^(9841058909213639608488/353)-1)*v=1 :=
      unit_check 9841058909213639608489 19 (9841058909213639608488/353) 837321645197070832290 (lowBits 76 (9841058909213639608488/353)) (by decide +kernel) (by decide +kernel)
    have check_443 : ∃ v : ZMod 9841058909213639608489, ((19 : ZMod 9841058909213639608489)^(9841058909213639608488/443)-1)*v=1 :=
      unit_check 9841058909213639608489 19 (9841058909213639608488/443) 5460110088095577876806 (lowBits 76 (9841058909213639608488/443)) (by decide +kernel) (by decide +kernel)
    have check_201701350425881 : ∃ v : ZMod 9841058909213639608489, ((19 : ZMod 9841058909213639608489)^(9841058909213639608488/201701350425881)-1)*v=1 :=
      unit_check 9841058909213639608489 19 (9841058909213639608488/201701350425881) 9334524489686688407478 (lowBits 76 (9841058909213639608488/201701350425881)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_13
    · exact check_353
    · exact check_443
    · exact check_201701350425881

#print axioms prime_9841058909213639608489
end A154258.OptimalPrimeGraph
