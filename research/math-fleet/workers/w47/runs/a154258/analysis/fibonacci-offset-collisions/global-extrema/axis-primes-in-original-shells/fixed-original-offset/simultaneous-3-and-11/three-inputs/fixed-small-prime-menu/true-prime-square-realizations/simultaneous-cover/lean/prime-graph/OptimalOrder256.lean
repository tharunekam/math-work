import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder017
import OptimalOrder255

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_3952658191 : Nat.Prime 3952658191 := by
  apply prime_from_factor_list (F:=3952658190) (w:=6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,5,13,13,779617] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_779617
  · exact power_one (lowBits 34 3952658190) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 3952658191, ((6 : ZMod 3952658191)^(3952658190/2)-1)*v=1 :=
      unit_check 3952658191 6 (3952658190/2) 1976329095 (lowBits 34 (3952658190/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 3952658191, ((6 : ZMod 3952658191)^(3952658190/3)-1)*v=1 :=
      unit_check 3952658191 6 (3952658190/3) 2305383817 (lowBits 34 (3952658190/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 3952658191, ((6 : ZMod 3952658191)^(3952658190/5)-1)*v=1 :=
      unit_check 3952658191 6 (3952658190/5) 2026379627 (lowBits 34 (3952658190/5)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 3952658191, ((6 : ZMod 3952658191)^(3952658190/13)-1)*v=1 :=
      unit_check 3952658191 6 (3952658190/13) 2955224090 (lowBits 34 (3952658190/13)) (by decide +kernel) (by decide +kernel)
    have check_779617 : ∃ v : ZMod 3952658191, ((6 : ZMod 3952658191)^(3952658190/779617)-1)*v=1 :=
      unit_check 3952658191 6 (3952658190/779617) 2107514844 (lowBits 34 (3952658190/779617)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_13
    · exact check_13
    · exact check_779617

#print axioms prime_3952658191
end A154258.OptimalPrimeGraph
