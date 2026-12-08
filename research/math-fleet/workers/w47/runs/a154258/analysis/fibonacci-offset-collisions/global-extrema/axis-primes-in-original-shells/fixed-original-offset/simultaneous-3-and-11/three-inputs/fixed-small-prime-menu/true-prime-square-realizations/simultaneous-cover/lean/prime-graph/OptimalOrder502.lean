import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder501

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_4676848601 : Nat.Prime 4676848601 := by
  apply prime_from_factor_list (F:=4676848600) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,5,5,23384243] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_23384243
  · exact power_one (lowBits 35 4676848600) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 4676848601, ((3 : ZMod 4676848601)^(4676848600/2)-1)*v=1 :=
      unit_check 4676848601 3 (4676848600/2) 2338424300 (lowBits 35 (4676848600/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 4676848601, ((3 : ZMod 4676848601)^(4676848600/5)-1)*v=1 :=
      unit_check 4676848601 3 (4676848600/5) 338667623 (lowBits 35 (4676848600/5)) (by decide +kernel) (by decide +kernel)
    have check_23384243 : ∃ v : ZMod 4676848601, ((3 : ZMod 4676848601)^(4676848600/23384243)-1)*v=1 :=
      unit_check 4676848601 3 (4676848600/23384243) 3622440579 (lowBits 35 (4676848600/23384243)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_5
    · exact check_5
    · exact check_23384243

#print axioms prime_4676848601
end A154258.OptimalPrimeGraph
