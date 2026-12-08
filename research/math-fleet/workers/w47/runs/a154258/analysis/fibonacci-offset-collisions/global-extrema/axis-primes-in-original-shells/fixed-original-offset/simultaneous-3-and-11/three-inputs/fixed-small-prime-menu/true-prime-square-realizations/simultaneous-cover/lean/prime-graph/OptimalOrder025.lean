import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder017
import OptimalOrder018
import OptimalOrder024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_21131788210213644579643 : Nat.Prime 21131788210213644579643 := by
  apply prime_from_factor_list (F:=21131788210213644579642) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,13,16091,16836763511864129] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_16091
    · exact prime_16836763511864129
  · exact power_one (lowBits 77 21131788210213644579642) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 21131788210213644579643, ((2 : ZMod 21131788210213644579643)^(21131788210213644579642/2)-1)*v=1 :=
      unit_check 21131788210213644579643 2 (21131788210213644579642/2) 10565894105106822289821 (lowBits 77 (21131788210213644579642/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 21131788210213644579643, ((2 : ZMod 21131788210213644579643)^(21131788210213644579642/3)-1)*v=1 :=
      unit_check 21131788210213644579643 2 (21131788210213644579642/3) 11979459156918441030481 (lowBits 77 (21131788210213644579642/3)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 21131788210213644579643, ((2 : ZMod 21131788210213644579643)^(21131788210213644579642/13)-1)*v=1 :=
      unit_check 21131788210213644579643 2 (21131788210213644579642/13) 20072536297808256500686 (lowBits 77 (21131788210213644579642/13)) (by decide +kernel) (by decide +kernel)
    have check_16091 : ∃ v : ZMod 21131788210213644579643, ((2 : ZMod 21131788210213644579643)^(21131788210213644579642/16091)-1)*v=1 :=
      unit_check 21131788210213644579643 2 (21131788210213644579642/16091) 20710809682534719131567 (lowBits 77 (21131788210213644579642/16091)) (by decide +kernel) (by decide +kernel)
    have check_16836763511864129 : ∃ v : ZMod 21131788210213644579643, ((2 : ZMod 21131788210213644579643)^(21131788210213644579642/16836763511864129)-1)*v=1 :=
      unit_check 21131788210213644579643 2 (21131788210213644579642/16836763511864129) 13930426008825713821740 (lowBits 77 (21131788210213644579642/16836763511864129)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_13
    · exact check_16091
    · exact check_16836763511864129

#print axioms prime_21131788210213644579643
end A154258.OptimalPrimeGraph
