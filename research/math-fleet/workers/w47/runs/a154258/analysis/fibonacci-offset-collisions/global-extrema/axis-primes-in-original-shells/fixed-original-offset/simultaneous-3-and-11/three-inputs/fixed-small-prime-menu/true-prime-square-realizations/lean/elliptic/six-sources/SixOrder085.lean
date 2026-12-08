import ElementaryOrder
import SixOrder001
import SixOrder005
import SixOrder083
import SixOrder030
import SixOrder084

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1670479022213 : Nat.Prime 1670479022213 := by
  apply prime_from_factor_list (F:=8260252) (w:=1176156591748) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,7,11,13,2063] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_2063
  · exact power_one (lowBits 25 8260252) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1670479022213, ((1176156591748 : ZMod 1670479022213)^(8260252/2)-1)*v=1 :=
      unit_check 1670479022213 1176156591748 (8260252/2) 835239511106 (lowBits 25 (8260252/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 1670479022213, ((1176156591748 : ZMod 1670479022213)^(8260252/7)-1)*v=1 :=
      unit_check 1670479022213 1176156591748 (8260252/7) 568475088281 (lowBits 25 (8260252/7)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 1670479022213, ((1176156591748 : ZMod 1670479022213)^(8260252/11)-1)*v=1 :=
      unit_check 1670479022213 1176156591748 (8260252/11) 1376269212369 (lowBits 25 (8260252/11)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 1670479022213, ((1176156591748 : ZMod 1670479022213)^(8260252/13)-1)*v=1 :=
      unit_check 1670479022213 1176156591748 (8260252/13) 875797456108 (lowBits 25 (8260252/13)) (by decide +kernel) (by decide +kernel)
    have check_2063 : ∃ v : ZMod 1670479022213, ((1176156591748 : ZMod 1670479022213)^(8260252/2063)-1)*v=1 :=
      unit_check 1670479022213 1176156591748 (8260252/2063) 1574504771339 (lowBits 25 (8260252/2063)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_7
    · exact check_11
    · exact check_13
    · exact check_2063

#print axioms prime_1670479022213
end A154258.SixPrimeGraph
