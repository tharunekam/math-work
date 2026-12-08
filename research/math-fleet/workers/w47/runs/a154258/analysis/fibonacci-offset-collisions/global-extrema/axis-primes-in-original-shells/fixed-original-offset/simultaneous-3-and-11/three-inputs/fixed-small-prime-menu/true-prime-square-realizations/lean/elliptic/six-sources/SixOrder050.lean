import ElementaryOrder
import SixOrder001
import SixOrder030
import SixOrder027
import SixOrder047
import SixOrder049

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_19119242015409278627 : Nat.Prime 19119242015409278627 := by
  apply prime_from_factor_list (F:=19119242015409278626) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,13,23,61979,515851766153] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_13
    · exact prime_23
    · exact prime_61979
    · exact prime_515851766153
  · exact power_one (lowBits 67 19119242015409278626) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 19119242015409278627, ((2 : ZMod 19119242015409278627)^(19119242015409278626/2)-1)*v=1 :=
      unit_check 19119242015409278627 2 (19119242015409278626/2) 9559621007704639313 (lowBits 67 (19119242015409278626/2)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 19119242015409278627, ((2 : ZMod 19119242015409278627)^(19119242015409278626/13)-1)*v=1 :=
      unit_check 19119242015409278627 2 (19119242015409278626/13) 11043162137890314537 (lowBits 67 (19119242015409278626/13)) (by decide +kernel) (by decide +kernel)
    have check_23 : ∃ v : ZMod 19119242015409278627, ((2 : ZMod 19119242015409278627)^(19119242015409278626/23)-1)*v=1 :=
      unit_check 19119242015409278627 2 (19119242015409278626/23) 5360676454432991715 (lowBits 67 (19119242015409278626/23)) (by decide +kernel) (by decide +kernel)
    have check_61979 : ∃ v : ZMod 19119242015409278627, ((2 : ZMod 19119242015409278627)^(19119242015409278626/61979)-1)*v=1 :=
      unit_check 19119242015409278627 2 (19119242015409278626/61979) 17042061557589800382 (lowBits 67 (19119242015409278626/61979)) (by decide +kernel) (by decide +kernel)
    have check_515851766153 : ∃ v : ZMod 19119242015409278627, ((2 : ZMod 19119242015409278627)^(19119242015409278626/515851766153)-1)*v=1 :=
      unit_check 19119242015409278627 2 (19119242015409278626/515851766153) 14132295723818100049 (lowBits 67 (19119242015409278626/515851766153)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_13
    · exact check_23
    · exact check_61979
    · exact check_515851766153

#print axioms prime_19119242015409278627
end A154258.SixPrimeGraph
