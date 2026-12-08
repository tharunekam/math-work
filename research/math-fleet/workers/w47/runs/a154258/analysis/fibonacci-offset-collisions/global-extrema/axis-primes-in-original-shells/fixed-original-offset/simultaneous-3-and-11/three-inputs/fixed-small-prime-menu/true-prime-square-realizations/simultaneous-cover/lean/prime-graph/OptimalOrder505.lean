import ElementaryOrder
import OptimalOrder001
import OptimalOrder263
import OptimalOrder504

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_101705799132398573639 : Nat.Prime 101705799132398573639 := by
  apply prime_from_factor_list (F:=101705799132398573638) (w:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,67,758998500988049057] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_67
    · exact prime_758998500988049057
  · exact power_one (lowBits 69 101705799132398573638) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 101705799132398573639, ((7 : ZMod 101705799132398573639)^(101705799132398573638/2)-1)*v=1 :=
      unit_check 101705799132398573639 7 (101705799132398573638/2) 50852899566199286819 (lowBits 69 (101705799132398573638/2)) (by decide +kernel) (by decide +kernel)
    have check_67 : ∃ v : ZMod 101705799132398573639, ((7 : ZMod 101705799132398573639)^(101705799132398573638/67)-1)*v=1 :=
      unit_check 101705799132398573639 7 (101705799132398573638/67) 79245177108062469216 (lowBits 69 (101705799132398573638/67)) (by decide +kernel) (by decide +kernel)
    have check_758998500988049057 : ∃ v : ZMod 101705799132398573639, ((7 : ZMod 101705799132398573639)^(101705799132398573638/758998500988049057)-1)*v=1 :=
      unit_check 101705799132398573639 7 (101705799132398573638/758998500988049057) 72780876434156888819 (lowBits 69 (101705799132398573638/758998500988049057)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_67
    · exact check_758998500988049057

#print axioms prime_101705799132398573639
end A154258.OptimalPrimeGraph
