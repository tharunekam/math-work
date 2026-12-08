import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder010
import OptimalOrder011

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1929539641 : Nat.Prime 1929539641 := by
  apply prime_from_factor_list (F:=10660440) (w:=1908570944) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,3,5,7,7,7,7,37] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_37
  · exact power_one (lowBits 26 10660440) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1929539641, ((1908570944 : ZMod 1929539641)^(10660440/2)-1)*v=1 :=
      unit_check 1929539641 1908570944 (10660440/2) 964769820 (lowBits 26 (10660440/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1929539641, ((1908570944 : ZMod 1929539641)^(10660440/3)-1)*v=1 :=
      unit_check 1929539641 1908570944 (10660440/3) 120927118 (lowBits 26 (10660440/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 1929539641, ((1908570944 : ZMod 1929539641)^(10660440/5)-1)*v=1 :=
      unit_check 1929539641 1908570944 (10660440/5) 1379530867 (lowBits 26 (10660440/5)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 1929539641, ((1908570944 : ZMod 1929539641)^(10660440/7)-1)*v=1 :=
      unit_check 1929539641 1908570944 (10660440/7) 54613715 (lowBits 26 (10660440/7)) (by decide +kernel) (by decide +kernel)
    have check_37 : ∃ v : ZMod 1929539641, ((1908570944 : ZMod 1929539641)^(10660440/37)-1)*v=1 :=
      unit_check 1929539641 1908570944 (10660440/37) 914470170 (lowBits 26 (10660440/37)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_7
    · exact check_7
    · exact check_7
    · exact check_7
    · exact check_37

#print axioms prime_1929539641
end A154258.OptimalPrimeGraph
