import ElementaryOrder
import OptimalOrder001
import OptimalOrder064
import OptimalOrder065
import OptimalOrder067

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_662974476372743747 : Nat.Prime 662974476372743747 := by
  apply prime_from_factor_list (F:=662974476372743746) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,1861,5581,31915997153] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_1861
    · exact prime_5581
    · exact prime_31915997153
  · exact power_one (lowBits 62 662974476372743746) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 662974476372743747, ((2 : ZMod 662974476372743747)^(662974476372743746/2)-1)*v=1 :=
      unit_check 662974476372743747 2 (662974476372743746/2) 331487238186371873 (lowBits 62 (662974476372743746/2)) (by decide +kernel) (by decide +kernel)
    have check_1861 : ∃ v : ZMod 662974476372743747, ((2 : ZMod 662974476372743747)^(662974476372743746/1861)-1)*v=1 :=
      unit_check 662974476372743747 2 (662974476372743746/1861) 389980838579043948 (lowBits 62 (662974476372743746/1861)) (by decide +kernel) (by decide +kernel)
    have check_5581 : ∃ v : ZMod 662974476372743747, ((2 : ZMod 662974476372743747)^(662974476372743746/5581)-1)*v=1 :=
      unit_check 662974476372743747 2 (662974476372743746/5581) 586763842296589491 (lowBits 62 (662974476372743746/5581)) (by decide +kernel) (by decide +kernel)
    have check_31915997153 : ∃ v : ZMod 662974476372743747, ((2 : ZMod 662974476372743747)^(662974476372743746/31915997153)-1)*v=1 :=
      unit_check 662974476372743747 2 (662974476372743746/31915997153) 551026159709522120 (lowBits 62 (662974476372743746/31915997153)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_1861
    · exact check_5581
    · exact check_31915997153

#print axioms prime_662974476372743747
end A154258.OptimalPrimeGraph
