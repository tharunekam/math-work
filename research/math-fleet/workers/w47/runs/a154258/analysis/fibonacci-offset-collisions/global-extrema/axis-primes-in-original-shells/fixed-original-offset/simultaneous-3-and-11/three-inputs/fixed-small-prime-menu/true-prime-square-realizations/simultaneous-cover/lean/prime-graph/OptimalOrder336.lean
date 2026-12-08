import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder335

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_500365814243 : Nat.Prime 500365814243 := by
  apply prime_from_factor_list (F:=500365814242) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,7,35740415303] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_7
    · exact prime_35740415303
  · exact power_one (lowBits 41 500365814242) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 500365814243, ((2 : ZMod 500365814243)^(500365814242/2)-1)*v=1 :=
      unit_check 500365814243 2 (500365814242/2) 250182907121 (lowBits 41 (500365814242/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 500365814243, ((2 : ZMod 500365814243)^(500365814242/7)-1)*v=1 :=
      unit_check 500365814243 2 (500365814242/7) 322657487565 (lowBits 41 (500365814242/7)) (by decide +kernel) (by decide +kernel)
    have check_35740415303 : ∃ v : ZMod 500365814243, ((2 : ZMod 500365814243)^(500365814242/35740415303)-1)*v=1 :=
      unit_check 500365814243 2 (500365814242/35740415303) 116119808689 (lowBits 41 (500365814242/35740415303)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_7
    · exact check_35740415303

#print axioms prime_500365814243
end A154258.OptimalPrimeGraph
