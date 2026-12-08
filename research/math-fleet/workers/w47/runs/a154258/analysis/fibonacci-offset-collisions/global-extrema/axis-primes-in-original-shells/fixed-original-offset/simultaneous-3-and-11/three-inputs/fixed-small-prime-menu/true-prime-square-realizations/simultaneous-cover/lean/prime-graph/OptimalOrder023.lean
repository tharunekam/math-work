import ElementaryOrder
import OptimalOrder001
import OptimalOrder020
import OptimalOrder021
import OptimalOrder022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_2167487249 : Nat.Prime 2167487249 := by
  apply prime_from_factor_list (F:=2167487248) (w:=6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,23,59,99829] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_59
    · exact prime_99829
  · exact power_one (lowBits 34 2167487248) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 2167487249, ((6 : ZMod 2167487249)^(2167487248/2)-1)*v=1 :=
      unit_check 2167487249 6 (2167487248/2) 1083743624 (lowBits 34 (2167487248/2)) (by decide +kernel) (by decide +kernel)
    have check_23 : ∃ v : ZMod 2167487249, ((6 : ZMod 2167487249)^(2167487248/23)-1)*v=1 :=
      unit_check 2167487249 6 (2167487248/23) 1064769279 (lowBits 34 (2167487248/23)) (by decide +kernel) (by decide +kernel)
    have check_59 : ∃ v : ZMod 2167487249, ((6 : ZMod 2167487249)^(2167487248/59)-1)*v=1 :=
      unit_check 2167487249 6 (2167487248/59) 129234174 (lowBits 34 (2167487248/59)) (by decide +kernel) (by decide +kernel)
    have check_99829 : ∃ v : ZMod 2167487249, ((6 : ZMod 2167487249)^(2167487248/99829)-1)*v=1 :=
      unit_check 2167487249 6 (2167487248/99829) 242737511 (lowBits 34 (2167487248/99829)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_23
    · exact check_59
    · exact check_99829

#print axioms prime_2167487249
end A154258.OptimalPrimeGraph
