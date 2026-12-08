import ElementaryOrder
import OptimalOrder001
import OptimalOrder467
import OptimalOrder472

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_89027024432980980419 : Nat.Prime 89027024432980980419 := by
  apply prime_from_factor_list (F:=89027024432980980418) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,379,117449900307362771] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_379
    · exact prime_117449900307362771
  · exact power_one (lowBits 69 89027024432980980418) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 89027024432980980419, ((2 : ZMod 89027024432980980419)^(89027024432980980418/2)-1)*v=1 :=
      unit_check 89027024432980980419 2 (89027024432980980418/2) 44513512216490490209 (lowBits 69 (89027024432980980418/2)) (by decide +kernel) (by decide +kernel)
    have check_379 : ∃ v : ZMod 89027024432980980419, ((2 : ZMod 89027024432980980419)^(89027024432980980418/379)-1)*v=1 :=
      unit_check 89027024432980980419 2 (89027024432980980418/379) 51631336388303413900 (lowBits 69 (89027024432980980418/379)) (by decide +kernel) (by decide +kernel)
    have check_117449900307362771 : ∃ v : ZMod 89027024432980980419, ((2 : ZMod 89027024432980980419)^(89027024432980980418/117449900307362771)-1)*v=1 :=
      unit_check 89027024432980980419 2 (89027024432980980418/117449900307362771) 60559369840198369291 (lowBits 69 (89027024432980980418/117449900307362771)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_379
    · exact check_117449900307362771

#print axioms prime_89027024432980980419
end A154258.OptimalPrimeGraph
