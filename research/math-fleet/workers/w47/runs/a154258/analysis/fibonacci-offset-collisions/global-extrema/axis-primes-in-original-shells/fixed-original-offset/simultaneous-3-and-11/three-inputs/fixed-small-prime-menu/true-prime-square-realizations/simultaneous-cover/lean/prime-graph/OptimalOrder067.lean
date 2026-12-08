import ElementaryOrder
import OptimalOrder001
import OptimalOrder017
import OptimalOrder066

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_31915997153 : Nat.Prime 31915997153 := by
  apply prime_from_factor_list (F:=31915997152) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,13,76721147] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_76721147
  · exact power_one (lowBits 37 31915997152) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 31915997153, ((3 : ZMod 31915997153)^(31915997152/2)-1)*v=1 :=
      unit_check 31915997153 3 (31915997152/2) 15957998576 (lowBits 37 (31915997152/2)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 31915997153, ((3 : ZMod 31915997153)^(31915997152/13)-1)*v=1 :=
      unit_check 31915997153 3 (31915997152/13) 30162805589 (lowBits 37 (31915997152/13)) (by decide +kernel) (by decide +kernel)
    have check_76721147 : ∃ v : ZMod 31915997153, ((3 : ZMod 31915997153)^(31915997152/76721147)-1)*v=1 :=
      unit_check 31915997153 3 (31915997152/76721147) 2156102654 (lowBits 37 (31915997152/76721147)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_13
    · exact check_76721147

#print axioms prime_31915997153
end A154258.OptimalPrimeGraph
