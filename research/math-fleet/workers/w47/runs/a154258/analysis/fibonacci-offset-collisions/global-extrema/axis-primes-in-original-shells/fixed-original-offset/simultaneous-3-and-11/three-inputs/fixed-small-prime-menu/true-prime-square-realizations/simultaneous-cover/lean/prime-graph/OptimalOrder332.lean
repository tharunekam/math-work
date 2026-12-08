import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder017
import OptimalOrder083
import OptimalOrder084

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_702981163 : Nat.Prime 702981163 := by
  apply prime_from_factor_list (F:=450918) (w:=468122288) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,3,13,41,47] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_41
    · exact prime_47
  · exact power_one (lowBits 21 450918) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 702981163, ((468122288 : ZMod 702981163)^(450918/2)-1)*v=1 :=
      unit_check 702981163 468122288 (450918/2) 351490581 (lowBits 21 (450918/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 702981163, ((468122288 : ZMod 702981163)^(450918/3)-1)*v=1 :=
      unit_check 702981163 468122288 (450918/3) 204647826 (lowBits 21 (450918/3)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 702981163, ((468122288 : ZMod 702981163)^(450918/13)-1)*v=1 :=
      unit_check 702981163 468122288 (450918/13) 429803294 (lowBits 21 (450918/13)) (by decide +kernel) (by decide +kernel)
    have check_41 : ∃ v : ZMod 702981163, ((468122288 : ZMod 702981163)^(450918/41)-1)*v=1 :=
      unit_check 702981163 468122288 (450918/41) 344506524 (lowBits 21 (450918/41)) (by decide +kernel) (by decide +kernel)
    have check_47 : ∃ v : ZMod 702981163, ((468122288 : ZMod 702981163)^(450918/47)-1)*v=1 :=
      unit_check 702981163 468122288 (450918/47) 17798833 (lowBits 21 (450918/47)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_13
    · exact check_41
    · exact check_47

#print axioms prime_702981163
end A154258.OptimalPrimeGraph
