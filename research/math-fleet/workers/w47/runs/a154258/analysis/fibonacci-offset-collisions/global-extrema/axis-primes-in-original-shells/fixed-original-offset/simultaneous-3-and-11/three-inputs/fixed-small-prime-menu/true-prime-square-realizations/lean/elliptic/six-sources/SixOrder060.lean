import ElementaryOrder
import SixOrder001
import SixOrder004
import SixOrder029
import SixOrder027
import SixOrder058
import SixOrder059

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_844359915181 : Nat.Prime 844359915181 := by
  apply prime_from_factor_list (F:=844359915180) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,5,23,197,3105863] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_197
    · exact prime_3105863
  · exact power_one (lowBits 42 844359915180) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 844359915181, ((2 : ZMod 844359915181)^(844359915180/2)-1)*v=1 :=
      unit_check 844359915181 2 (844359915180/2) 422179957590 (lowBits 42 (844359915180/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 844359915181, ((2 : ZMod 844359915181)^(844359915180/3)-1)*v=1 :=
      unit_check 844359915181 2 (844359915180/3) 336479041668 (lowBits 42 (844359915180/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 844359915181, ((2 : ZMod 844359915181)^(844359915180/5)-1)*v=1 :=
      unit_check 844359915181 2 (844359915180/5) 738270725770 (lowBits 42 (844359915180/5)) (by decide +kernel) (by decide +kernel)
    have check_23 : ∃ v : ZMod 844359915181, ((2 : ZMod 844359915181)^(844359915180/23)-1)*v=1 :=
      unit_check 844359915181 2 (844359915180/23) 45628580993 (lowBits 42 (844359915180/23)) (by decide +kernel) (by decide +kernel)
    have check_197 : ∃ v : ZMod 844359915181, ((2 : ZMod 844359915181)^(844359915180/197)-1)*v=1 :=
      unit_check 844359915181 2 (844359915180/197) 52720448291 (lowBits 42 (844359915180/197)) (by decide +kernel) (by decide +kernel)
    have check_3105863 : ∃ v : ZMod 844359915181, ((2 : ZMod 844359915181)^(844359915180/3105863)-1)*v=1 :=
      unit_check 844359915181 2 (844359915180/3105863) 203297769979 (lowBits 42 (844359915180/3105863)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_23
    · exact check_197
    · exact check_3105863

#print axioms prime_844359915181
end A154258.SixPrimeGraph
