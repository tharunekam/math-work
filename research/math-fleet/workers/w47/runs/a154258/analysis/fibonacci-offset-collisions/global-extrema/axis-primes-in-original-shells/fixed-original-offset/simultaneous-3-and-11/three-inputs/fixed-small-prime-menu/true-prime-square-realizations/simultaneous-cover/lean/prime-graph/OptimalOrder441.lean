import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder119
import OptimalOrder440

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_3268578550477 : Nat.Prime 3268578550477 := by
  apply prime_from_factor_list (F:=19312932) (w:=2947601899347) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,1039,1549] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1039
    · exact prime_1549
  · exact power_one (lowBits 27 19312932) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 3268578550477, ((2947601899347 : ZMod 3268578550477)^(19312932/2)-1)*v=1 :=
      unit_check 3268578550477 2947601899347 (19312932/2) 1634289275238 (lowBits 27 (19312932/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 3268578550477, ((2947601899347 : ZMod 3268578550477)^(19312932/3)-1)*v=1 :=
      unit_check 3268578550477 2947601899347 (19312932/3) 1676098539440 (lowBits 27 (19312932/3)) (by decide +kernel) (by decide +kernel)
    have check_1039 : ∃ v : ZMod 3268578550477, ((2947601899347 : ZMod 3268578550477)^(19312932/1039)-1)*v=1 :=
      unit_check 3268578550477 2947601899347 (19312932/1039) 807463819061 (lowBits 27 (19312932/1039)) (by decide +kernel) (by decide +kernel)
    have check_1549 : ∃ v : ZMod 3268578550477, ((2947601899347 : ZMod 3268578550477)^(19312932/1549)-1)*v=1 :=
      unit_check 3268578550477 2947601899347 (19312932/1549) 846595031043 (lowBits 27 (19312932/1549)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_1039
    · exact check_1549

#print axioms prime_3268578550477
end A154258.OptimalPrimeGraph
