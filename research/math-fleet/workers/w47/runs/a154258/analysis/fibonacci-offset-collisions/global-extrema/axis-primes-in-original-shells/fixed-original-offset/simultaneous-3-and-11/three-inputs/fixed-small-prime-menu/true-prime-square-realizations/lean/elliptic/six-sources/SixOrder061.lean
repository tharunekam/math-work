import ElementaryOrder
import SixOrder001
import SixOrder028
import SixOrder057
import SixOrder060

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_131992030660924283 : Nat.Prime 131992030660924283 := by
  apply prime_from_factor_list (F:=131992030660924282) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,47,1663,844359915181] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_47
    · exact prime_1663
    · exact prime_844359915181
  · exact power_one (lowBits 59 131992030660924282) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 131992030660924283, ((2 : ZMod 131992030660924283)^(131992030660924282/2)-1)*v=1 :=
      unit_check 131992030660924283 2 (131992030660924282/2) 65996015330462141 (lowBits 59 (131992030660924282/2)) (by decide +kernel) (by decide +kernel)
    have check_47 : ∃ v : ZMod 131992030660924283, ((2 : ZMod 131992030660924283)^(131992030660924282/47)-1)*v=1 :=
      unit_check 131992030660924283 2 (131992030660924282/47) 95886272339998861 (lowBits 59 (131992030660924282/47)) (by decide +kernel) (by decide +kernel)
    have check_1663 : ∃ v : ZMod 131992030660924283, ((2 : ZMod 131992030660924283)^(131992030660924282/1663)-1)*v=1 :=
      unit_check 131992030660924283 2 (131992030660924282/1663) 93612029015603489 (lowBits 59 (131992030660924282/1663)) (by decide +kernel) (by decide +kernel)
    have check_844359915181 : ∃ v : ZMod 131992030660924283, ((2 : ZMod 131992030660924283)^(131992030660924282/844359915181)-1)*v=1 :=
      unit_check 131992030660924283 2 (131992030660924282/844359915181) 692701738623522 (lowBits 59 (131992030660924282/844359915181)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_47
    · exact check_1663
    · exact check_844359915181

#print axioms prime_131992030660924283
end A154258.SixPrimeGraph
