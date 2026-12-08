import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder232

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_121153389659 : Nat.Prime 121153389659 := by
  apply prime_from_factor_list (F:=121153389658) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,7,8653813547] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_7
    · exact prime_8653813547
  · exact power_one (lowBits 39 121153389658) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 121153389659, ((2 : ZMod 121153389659)^(121153389658/2)-1)*v=1 :=
      unit_check 121153389659 2 (121153389658/2) 60576694829 (lowBits 39 (121153389658/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 121153389659, ((2 : ZMod 121153389659)^(121153389658/7)-1)*v=1 :=
      unit_check 121153389659 2 (121153389658/7) 73590988986 (lowBits 39 (121153389658/7)) (by decide +kernel) (by decide +kernel)
    have check_8653813547 : ∃ v : ZMod 121153389659, ((2 : ZMod 121153389659)^(121153389658/8653813547)-1)*v=1 :=
      unit_check 121153389659 2 (121153389658/8653813547) 77300639816 (lowBits 39 (121153389658/8653813547)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_7
    · exact check_8653813547

#print axioms prime_121153389659
end A154258.OptimalPrimeGraph
