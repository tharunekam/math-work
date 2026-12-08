import ElementaryOrder
import SixOrder001
import SixOrder008
import SixOrder009

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_148708126409 : Nat.Prime 148708126409 := by
  apply prime_from_factor_list (F:=15825064) (w:=46305016998) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,401,4933] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_401
    · exact prime_4933
  · exact power_one (lowBits 26 15825064) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 148708126409, ((46305016998 : ZMod 148708126409)^(15825064/2)-1)*v=1 :=
      unit_check 148708126409 46305016998 (15825064/2) 74354063204 (lowBits 26 (15825064/2)) (by decide +kernel) (by decide +kernel)
    have check_401 : ∃ v : ZMod 148708126409, ((46305016998 : ZMod 148708126409)^(15825064/401)-1)*v=1 :=
      unit_check 148708126409 46305016998 (15825064/401) 71151570718 (lowBits 26 (15825064/401)) (by decide +kernel) (by decide +kernel)
    have check_4933 : ∃ v : ZMod 148708126409, ((46305016998 : ZMod 148708126409)^(15825064/4933)-1)*v=1 :=
      unit_check 148708126409 46305016998 (15825064/4933) 133910724227 (lowBits 26 (15825064/4933)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_401
    · exact check_4933

#print axioms prime_148708126409
end A154258.SixPrimeGraph
