import ElementaryOrder
import OptimalOrder001
import OptimalOrder379

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_20300818949 : Nat.Prime 20300818949 := by
  apply prime_from_factor_list (F:=20300818948) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,5075204737] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5075204737
  · exact power_one (lowBits 37 20300818948) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 20300818949, ((2 : ZMod 20300818949)^(20300818948/2)-1)*v=1 :=
      unit_check 20300818949 2 (20300818948/2) 10150409474 (lowBits 37 (20300818948/2)) (by decide +kernel) (by decide +kernel)
    have check_5075204737 : ∃ v : ZMod 20300818949, ((2 : ZMod 20300818949)^(20300818948/5075204737)-1)*v=1 :=
      unit_check 20300818949 2 (20300818948/5075204737) 1353387930 (lowBits 37 (20300818948/5075204737)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_5075204737

#print axioms prime_20300818949
end A154258.OptimalPrimeGraph
