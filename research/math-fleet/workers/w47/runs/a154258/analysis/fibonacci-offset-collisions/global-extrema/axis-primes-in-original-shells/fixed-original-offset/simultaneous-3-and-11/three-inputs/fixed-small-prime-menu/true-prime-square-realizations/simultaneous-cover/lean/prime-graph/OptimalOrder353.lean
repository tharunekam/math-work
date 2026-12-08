import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder096
import OptimalOrder352

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1087378346698807 : Nat.Prime 1087378346698807 := by
  apply prime_from_factor_list (F:=55939074) (w:=38105873737879) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,61,152839] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_152839
  · exact power_one (lowBits 28 55939074) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1087378346698807, ((38105873737879 : ZMod 1087378346698807)^(55939074/2)-1)*v=1 :=
      unit_check 1087378346698807 38105873737879 (55939074/2) 543689173349403 (lowBits 28 (55939074/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1087378346698807, ((38105873737879 : ZMod 1087378346698807)^(55939074/3)-1)*v=1 :=
      unit_check 1087378346698807 38105873737879 (55939074/3) 361160910893363 (lowBits 28 (55939074/3)) (by decide +kernel) (by decide +kernel)
    have check_61 : ∃ v : ZMod 1087378346698807, ((38105873737879 : ZMod 1087378346698807)^(55939074/61)-1)*v=1 :=
      unit_check 1087378346698807 38105873737879 (55939074/61) 506060002068133 (lowBits 28 (55939074/61)) (by decide +kernel) (by decide +kernel)
    have check_152839 : ∃ v : ZMod 1087378346698807, ((38105873737879 : ZMod 1087378346698807)^(55939074/152839)-1)*v=1 :=
      unit_check 1087378346698807 38105873737879 (55939074/152839) 388057991646078 (lowBits 28 (55939074/152839)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_61
    · exact check_152839

#print axioms prime_1087378346698807
end A154258.OptimalPrimeGraph
