import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder212
import OptimalOrder213

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_387221686571 : Nat.Prime 387221686571 := by
  apply prime_from_factor_list (F:=8370370) (w:=47657662804) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,5,211,3967] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_5
    · exact prime_211
    · exact prime_3967
  · exact power_one (lowBits 25 8370370) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 387221686571, ((47657662804 : ZMod 387221686571)^(8370370/2)-1)*v=1 :=
      unit_check 387221686571 47657662804 (8370370/2) 193610843285 (lowBits 25 (8370370/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 387221686571, ((47657662804 : ZMod 387221686571)^(8370370/5)-1)*v=1 :=
      unit_check 387221686571 47657662804 (8370370/5) 375124887390 (lowBits 25 (8370370/5)) (by decide +kernel) (by decide +kernel)
    have check_211 : ∃ v : ZMod 387221686571, ((47657662804 : ZMod 387221686571)^(8370370/211)-1)*v=1 :=
      unit_check 387221686571 47657662804 (8370370/211) 3274861565 (lowBits 25 (8370370/211)) (by decide +kernel) (by decide +kernel)
    have check_3967 : ∃ v : ZMod 387221686571, ((47657662804 : ZMod 387221686571)^(8370370/3967)-1)*v=1 :=
      unit_check 387221686571 47657662804 (8370370/3967) 169859114656 (lowBits 25 (8370370/3967)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_5
    · exact check_211
    · exact check_3967

#print axioms prime_387221686571
end A154258.OptimalPrimeGraph
