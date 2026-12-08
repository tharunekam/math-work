import ElementaryOrder
import OptimalOrder001
import OptimalOrder152
import OptimalOrder332
import OptimalOrder336

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_87233440021452553943033 : Nat.Prime 87233440021452553943033 := by
  apply prime_from_factor_list (F:=87233440021452553943032) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,31,702981163,500365814243] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_702981163
    · exact prime_500365814243
  · exact power_one (lowBits 79 87233440021452553943032) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 87233440021452553943033, ((3 : ZMod 87233440021452553943033)^(87233440021452553943032/2)-1)*v=1 :=
      unit_check 87233440021452553943033 3 (87233440021452553943032/2) 43616720010726276971516 (lowBits 79 (87233440021452553943032/2)) (by decide +kernel) (by decide +kernel)
    have check_31 : ∃ v : ZMod 87233440021452553943033, ((3 : ZMod 87233440021452553943033)^(87233440021452553943032/31)-1)*v=1 :=
      unit_check 87233440021452553943033 3 (87233440021452553943032/31) 38597330506205492231543 (lowBits 79 (87233440021452553943032/31)) (by decide +kernel) (by decide +kernel)
    have check_702981163 : ∃ v : ZMod 87233440021452553943033, ((3 : ZMod 87233440021452553943033)^(87233440021452553943032/702981163)-1)*v=1 :=
      unit_check 87233440021452553943033 3 (87233440021452553943032/702981163) 31049774087006223647677 (lowBits 79 (87233440021452553943032/702981163)) (by decide +kernel) (by decide +kernel)
    have check_500365814243 : ∃ v : ZMod 87233440021452553943033, ((3 : ZMod 87233440021452553943033)^(87233440021452553943032/500365814243)-1)*v=1 :=
      unit_check 87233440021452553943033 3 (87233440021452553943032/500365814243) 51336440659825205245350 (lowBits 79 (87233440021452553943032/500365814243)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_31
    · exact check_702981163
    · exact check_500365814243

#print axioms prime_87233440021452553943033
end A154258.OptimalPrimeGraph
