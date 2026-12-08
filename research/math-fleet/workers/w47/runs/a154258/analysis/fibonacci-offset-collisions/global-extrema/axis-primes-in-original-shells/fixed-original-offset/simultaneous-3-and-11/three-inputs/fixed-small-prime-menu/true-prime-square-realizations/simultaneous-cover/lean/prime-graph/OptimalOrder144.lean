import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder143

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1681421660456899 : Nat.Prime 1681421660456899 := by
  apply prime_from_factor_list (F:=1681421660456898) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,280236943409483] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_280236943409483
  · exact power_one (lowBits 53 1681421660456898) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1681421660456899, ((3 : ZMod 1681421660456899)^(1681421660456898/2)-1)*v=1 :=
      unit_check 1681421660456899 3 (1681421660456898/2) 840710830228449 (lowBits 53 (1681421660456898/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1681421660456899, ((3 : ZMod 1681421660456899)^(1681421660456898/3)-1)*v=1 :=
      unit_check 1681421660456899 3 (1681421660456898/3) 1506861403789888 (lowBits 53 (1681421660456898/3)) (by decide +kernel) (by decide +kernel)
    have check_280236943409483 : ∃ v : ZMod 1681421660456899, ((3 : ZMod 1681421660456899)^(1681421660456898/280236943409483)-1)*v=1 :=
      unit_check 1681421660456899 3 (1681421660456898/280236943409483) 140888353417405 (lowBits 53 (1681421660456898/280236943409483)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_280236943409483

#print axioms prime_1681421660456899
end A154258.OptimalPrimeGraph
