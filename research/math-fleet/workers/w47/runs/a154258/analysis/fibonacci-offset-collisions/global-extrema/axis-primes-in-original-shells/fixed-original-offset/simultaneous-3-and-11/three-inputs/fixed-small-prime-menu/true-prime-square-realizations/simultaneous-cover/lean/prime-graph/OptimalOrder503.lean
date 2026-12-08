import ElementaryOrder
import OptimalOrder001
import OptimalOrder500
import OptimalOrder502

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_963430811807 : Nat.Prime 963430811807 := by
  apply prime_from_factor_list (F:=963430811806) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,103,4676848601] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_103
    · exact prime_4676848601
  · exact power_one (lowBits 42 963430811806) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 963430811807, ((5 : ZMod 963430811807)^(963430811806/2)-1)*v=1 :=
      unit_check 963430811807 5 (963430811806/2) 481715405903 (lowBits 42 (963430811806/2)) (by decide +kernel) (by decide +kernel)
    have check_103 : ∃ v : ZMod 963430811807, ((5 : ZMod 963430811807)^(963430811806/103)-1)*v=1 :=
      unit_check 963430811807 5 (963430811806/103) 723198749562 (lowBits 42 (963430811806/103)) (by decide +kernel) (by decide +kernel)
    have check_4676848601 : ∃ v : ZMod 963430811807, ((5 : ZMod 963430811807)^(963430811806/4676848601)-1)*v=1 :=
      unit_check 963430811807 5 (963430811806/4676848601) 940433433231 (lowBits 42 (963430811806/4676848601)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_103
    · exact check_4676848601

#print axioms prime_963430811807
end A154258.OptimalPrimeGraph
