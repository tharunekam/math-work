import ElementaryOrder
import OptimalOrder001
import OptimalOrder006
import OptimalOrder311

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1719013223 : Nat.Prime 1719013223 := by
  apply prime_from_factor_list (F:=1719013222) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,29,29638159] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_29
    · exact prime_29638159
  · exact power_one (lowBits 33 1719013222) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1719013223, ((5 : ZMod 1719013223)^(1719013222/2)-1)*v=1 :=
      unit_check 1719013223 5 (1719013222/2) 859506611 (lowBits 33 (1719013222/2)) (by decide +kernel) (by decide +kernel)
    have check_29 : ∃ v : ZMod 1719013223, ((5 : ZMod 1719013223)^(1719013222/29)-1)*v=1 :=
      unit_check 1719013223 5 (1719013222/29) 692076735 (lowBits 33 (1719013222/29)) (by decide +kernel) (by decide +kernel)
    have check_29638159 : ∃ v : ZMod 1719013223, ((5 : ZMod 1719013223)^(1719013222/29638159)-1)*v=1 :=
      unit_check 1719013223 5 (1719013222/29638159) 1390659473 (lowBits 33 (1719013222/29638159)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_29
    · exact check_29638159

#print axioms prime_1719013223
end A154258.OptimalPrimeGraph
