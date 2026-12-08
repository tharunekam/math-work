import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder233

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_21807610138621 : Nat.Prime 21807610138621 := by
  apply prime_from_factor_list (F:=21807610138620) (w:=13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,3,5,121153389659] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_121153389659
  · exact power_one (lowBits 47 21807610138620) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 21807610138621, ((13 : ZMod 21807610138621)^(21807610138620/2)-1)*v=1 :=
      unit_check 21807610138621 13 (21807610138620/2) 10903805069310 (lowBits 47 (21807610138620/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 21807610138621, ((13 : ZMod 21807610138621)^(21807610138620/3)-1)*v=1 :=
      unit_check 21807610138621 13 (21807610138620/3) 16511571503846 (lowBits 47 (21807610138620/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 21807610138621, ((13 : ZMod 21807610138621)^(21807610138620/5)-1)*v=1 :=
      unit_check 21807610138621 13 (21807610138620/5) 11556840953605 (lowBits 47 (21807610138620/5)) (by decide +kernel) (by decide +kernel)
    have check_121153389659 : ∃ v : ZMod 21807610138621, ((13 : ZMod 21807610138621)^(21807610138620/121153389659)-1)*v=1 :=
      unit_check 21807610138621 13 (21807610138620/121153389659) 9288027912710 (lowBits 47 (21807610138620/121153389659)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_5
    · exact check_121153389659

#print axioms prime_21807610138621
end A154258.OptimalPrimeGraph
