import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder346

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_84272990855407 : Nat.Prime 84272990855407 := by
  apply prime_from_factor_list (F:=10391694) (w:=42154755487362) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,1731949] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1731949
  · exact power_one (lowBits 26 10391694) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 84272990855407, ((42154755487362 : ZMod 84272990855407)^(10391694/2)-1)*v=1 :=
      unit_check 84272990855407 42154755487362 (10391694/2) 42136495427703 (lowBits 26 (10391694/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 84272990855407, ((42154755487362 : ZMod 84272990855407)^(10391694/3)-1)*v=1 :=
      unit_check 84272990855407 42154755487362 (10391694/3) 81524428447185 (lowBits 26 (10391694/3)) (by decide +kernel) (by decide +kernel)
    have check_1731949 : ∃ v : ZMod 84272990855407, ((42154755487362 : ZMod 84272990855407)^(10391694/1731949)-1)*v=1 :=
      unit_check 84272990855407 42154755487362 (10391694/1731949) 55314988846228 (lowBits 26 (10391694/1731949)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_1731949

#print axioms prime_84272990855407
end A154258.OptimalPrimeGraph
