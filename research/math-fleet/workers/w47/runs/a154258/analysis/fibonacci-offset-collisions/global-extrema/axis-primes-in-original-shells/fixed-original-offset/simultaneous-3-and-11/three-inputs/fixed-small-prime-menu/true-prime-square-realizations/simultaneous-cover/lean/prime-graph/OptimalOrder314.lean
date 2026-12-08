import ElementaryOrder
import OptimalOrder001
import OptimalOrder313

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_5225800197929 : Nat.Prime 5225800197929 := by
  apply prime_from_factor_list (F:=5225800197928) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,653225024741] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_653225024741
  · exact power_one (lowBits 45 5225800197928) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 5225800197929, ((3 : ZMod 5225800197929)^(5225800197928/2)-1)*v=1 :=
      unit_check 5225800197929 3 (5225800197928/2) 2612900098964 (lowBits 45 (5225800197928/2)) (by decide +kernel) (by decide +kernel)
    have check_653225024741 : ∃ v : ZMod 5225800197929, ((3 : ZMod 5225800197929)^(5225800197928/653225024741)-1)*v=1 :=
      unit_check 5225800197929 3 (5225800197928/653225024741) 1331145141881 (lowBits 45 (5225800197928/653225024741)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_653225024741

#print axioms prime_5225800197929
end A154258.OptimalPrimeGraph
