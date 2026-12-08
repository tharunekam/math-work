import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder010
import OptimalOrder225
import OptimalOrder322
import OptimalOrder325

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_38202338003743122466275341 : Nat.Prime 38202338003743122466275341 := by
  apply prime_from_factor_list (F:=38202338003743122466275340) (w:=10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,5,7,17,1949929,8231788194637417] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_1949929
    · exact prime_8231788194637417
  · exact power_one (lowBits 87 38202338003743122466275340) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 38202338003743122466275341, ((10 : ZMod 38202338003743122466275341)^(38202338003743122466275340/2)-1)*v=1 :=
      unit_check 38202338003743122466275341 10 (38202338003743122466275340/2) 19101169001871561233137670 (lowBits 87 (38202338003743122466275340/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 38202338003743122466275341, ((10 : ZMod 38202338003743122466275341)^(38202338003743122466275340/5)-1)*v=1 :=
      unit_check 38202338003743122466275341 10 (38202338003743122466275340/5) 587967959879657645302401 (lowBits 87 (38202338003743122466275340/5)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 38202338003743122466275341, ((10 : ZMod 38202338003743122466275341)^(38202338003743122466275340/7)-1)*v=1 :=
      unit_check 38202338003743122466275341 10 (38202338003743122466275340/7) 32728789641420678583669024 (lowBits 87 (38202338003743122466275340/7)) (by decide +kernel) (by decide +kernel)
    have check_17 : ∃ v : ZMod 38202338003743122466275341, ((10 : ZMod 38202338003743122466275341)^(38202338003743122466275340/17)-1)*v=1 :=
      unit_check 38202338003743122466275341 10 (38202338003743122466275340/17) 8847922157851252131599132 (lowBits 87 (38202338003743122466275340/17)) (by decide +kernel) (by decide +kernel)
    have check_1949929 : ∃ v : ZMod 38202338003743122466275341, ((10 : ZMod 38202338003743122466275341)^(38202338003743122466275340/1949929)-1)*v=1 :=
      unit_check 38202338003743122466275341 10 (38202338003743122466275340/1949929) 26566488391916231578376328 (lowBits 87 (38202338003743122466275340/1949929)) (by decide +kernel) (by decide +kernel)
    have check_8231788194637417 : ∃ v : ZMod 38202338003743122466275341, ((10 : ZMod 38202338003743122466275341)^(38202338003743122466275340/8231788194637417)-1)*v=1 :=
      unit_check 38202338003743122466275341 10 (38202338003743122466275340/8231788194637417) 21499485183926873108735780 (lowBits 87 (38202338003743122466275340/8231788194637417)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_5
    · exact check_7
    · exact check_17
    · exact check_1949929
    · exact check_8231788194637417

#print axioms prime_38202338003743122466275341
end A154258.OptimalPrimeGraph
