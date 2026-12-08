import ElementaryOrder
import OptimalOrder001
import OptimalOrder097
import OptimalOrder098
import OptimalOrder099

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_34536445733864283299 : Nat.Prime 34536445733864283299 := by
  apply prime_from_factor_list (F:=918046646882) (w:=31677250235372880531) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,181,613,4137097] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_181
    · exact prime_613
    · exact prime_4137097
  · exact power_one (lowBits 42 918046646882) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 34536445733864283299, ((31677250235372880531 : ZMod 34536445733864283299)^(918046646882/2)-1)*v=1 :=
      unit_check 34536445733864283299 31677250235372880531 (918046646882/2) 17268222866932141649 (lowBits 42 (918046646882/2)) (by decide +kernel) (by decide +kernel)
    have check_181 : ∃ v : ZMod 34536445733864283299, ((31677250235372880531 : ZMod 34536445733864283299)^(918046646882/181)-1)*v=1 :=
      unit_check 34536445733864283299 31677250235372880531 (918046646882/181) 24208067017156077406 (lowBits 42 (918046646882/181)) (by decide +kernel) (by decide +kernel)
    have check_613 : ∃ v : ZMod 34536445733864283299, ((31677250235372880531 : ZMod 34536445733864283299)^(918046646882/613)-1)*v=1 :=
      unit_check 34536445733864283299 31677250235372880531 (918046646882/613) 10791153792093532266 (lowBits 42 (918046646882/613)) (by decide +kernel) (by decide +kernel)
    have check_4137097 : ∃ v : ZMod 34536445733864283299, ((31677250235372880531 : ZMod 34536445733864283299)^(918046646882/4137097)-1)*v=1 :=
      unit_check 34536445733864283299 31677250235372880531 (918046646882/4137097) 31225615529701946088 (lowBits 42 (918046646882/4137097)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_181
    · exact check_613
    · exact check_4137097

#print axioms prime_34536445733864283299
end A154258.OptimalPrimeGraph
