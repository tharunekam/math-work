import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder020
import OptimalOrder280
import OptimalOrder281

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_12512126592248539 : Nat.Prime 12512126592248539 := by
  apply prime_from_factor_list (F:=1253482842) (w:=4987634312347153) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,23,307,29587] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_307
    · exact prime_29587
  · exact power_one (lowBits 33 1253482842) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 12512126592248539, ((4987634312347153 : ZMod 12512126592248539)^(1253482842/2)-1)*v=1 :=
      unit_check 12512126592248539 4987634312347153 (1253482842/2) 6256063296124269 (lowBits 33 (1253482842/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 12512126592248539, ((4987634312347153 : ZMod 12512126592248539)^(1253482842/3)-1)*v=1 :=
      unit_check 12512126592248539 4987634312347153 (1253482842/3) 2071826572440476 (lowBits 33 (1253482842/3)) (by decide +kernel) (by decide +kernel)
    have check_23 : ∃ v : ZMod 12512126592248539, ((4987634312347153 : ZMod 12512126592248539)^(1253482842/23)-1)*v=1 :=
      unit_check 12512126592248539 4987634312347153 (1253482842/23) 9268102788512394 (lowBits 33 (1253482842/23)) (by decide +kernel) (by decide +kernel)
    have check_307 : ∃ v : ZMod 12512126592248539, ((4987634312347153 : ZMod 12512126592248539)^(1253482842/307)-1)*v=1 :=
      unit_check 12512126592248539 4987634312347153 (1253482842/307) 10053426572588594 (lowBits 33 (1253482842/307)) (by decide +kernel) (by decide +kernel)
    have check_29587 : ∃ v : ZMod 12512126592248539, ((4987634312347153 : ZMod 12512126592248539)^(1253482842/29587)-1)*v=1 :=
      unit_check 12512126592248539 4987634312347153 (1253482842/29587) 11101784480071857 (lowBits 33 (1253482842/29587)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_23
    · exact check_307
    · exact check_29587

#print axioms prime_12512126592248539
end A154258.OptimalPrimeGraph
