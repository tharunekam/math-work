import ElementaryOrder
import OptimalOrder001
import OptimalOrder017
import OptimalOrder174
import OptimalOrder175

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_7778205685157439241072858457 : Nat.Prime 7778205685157439241072858457 := by
  apply prime_from_factor_list (F:=5202749983974712) (w:=217113054634380748706989017) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,13,909631,54996413] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_909631
    · exact prime_54996413
  · exact power_one (lowBits 55 5202749983974712) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 7778205685157439241072858457, ((217113054634380748706989017 : ZMod 7778205685157439241072858457)^(5202749983974712/2)-1)*v=1 :=
      unit_check 7778205685157439241072858457 217113054634380748706989017 (5202749983974712/2) 3889102842578719620536429228 (lowBits 55 (5202749983974712/2)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 7778205685157439241072858457, ((217113054634380748706989017 : ZMod 7778205685157439241072858457)^(5202749983974712/13)-1)*v=1 :=
      unit_check 7778205685157439241072858457 217113054634380748706989017 (5202749983974712/13) 1527898114646533464229962522 (lowBits 55 (5202749983974712/13)) (by decide +kernel) (by decide +kernel)
    have check_909631 : ∃ v : ZMod 7778205685157439241072858457, ((217113054634380748706989017 : ZMod 7778205685157439241072858457)^(5202749983974712/909631)-1)*v=1 :=
      unit_check 7778205685157439241072858457 217113054634380748706989017 (5202749983974712/909631) 5237479545368968958437997511 (lowBits 55 (5202749983974712/909631)) (by decide +kernel) (by decide +kernel)
    have check_54996413 : ∃ v : ZMod 7778205685157439241072858457, ((217113054634380748706989017 : ZMod 7778205685157439241072858457)^(5202749983974712/54996413)-1)*v=1 :=
      unit_check 7778205685157439241072858457 217113054634380748706989017 (5202749983974712/54996413) 4024410677247060368622373822 (lowBits 55 (5202749983974712/54996413)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_13
    · exact check_909631
    · exact check_54996413

#print axioms prime_7778205685157439241072858457
end A154258.OptimalPrimeGraph
