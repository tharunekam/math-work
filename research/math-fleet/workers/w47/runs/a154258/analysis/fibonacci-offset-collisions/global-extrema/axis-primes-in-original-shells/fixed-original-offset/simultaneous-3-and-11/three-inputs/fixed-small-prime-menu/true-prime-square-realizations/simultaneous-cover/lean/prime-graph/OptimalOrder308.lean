import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder111
import OptimalOrder120
import OptimalOrder307

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_60757627776778111165669 : Nat.Prime 60757627776778111165669 := by
  apply prime_from_factor_list (F:=60757627776778111165668) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,3,3,11,43,1189367077299704627] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_43
    · exact prime_1189367077299704627
  · exact power_one (lowBits 78 60757627776778111165668) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 60757627776778111165669, ((2 : ZMod 60757627776778111165669)^(60757627776778111165668/2)-1)*v=1 :=
      unit_check 60757627776778111165669 2 (60757627776778111165668/2) 30378813888389055582834 (lowBits 78 (60757627776778111165668/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 60757627776778111165669, ((2 : ZMod 60757627776778111165669)^(60757627776778111165668/3)-1)*v=1 :=
      unit_check 60757627776778111165669 2 (60757627776778111165668/3) 55697134552080366576617 (lowBits 78 (60757627776778111165668/3)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 60757627776778111165669, ((2 : ZMod 60757627776778111165669)^(60757627776778111165668/11)-1)*v=1 :=
      unit_check 60757627776778111165669 2 (60757627776778111165668/11) 34415863662163222942737 (lowBits 78 (60757627776778111165668/11)) (by decide +kernel) (by decide +kernel)
    have check_43 : ∃ v : ZMod 60757627776778111165669, ((2 : ZMod 60757627776778111165669)^(60757627776778111165668/43)-1)*v=1 :=
      unit_check 60757627776778111165669 2 (60757627776778111165668/43) 31472972615254321992194 (lowBits 78 (60757627776778111165668/43)) (by decide +kernel) (by decide +kernel)
    have check_1189367077299704627 : ∃ v : ZMod 60757627776778111165669, ((2 : ZMod 60757627776778111165669)^(60757627776778111165668/1189367077299704627)-1)*v=1 :=
      unit_check 60757627776778111165669 2 (60757627776778111165668/1189367077299704627) 39368271501574816179995 (lowBits 78 (60757627776778111165668/1189367077299704627)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_3
    · exact check_11
    · exact check_43
    · exact check_1189367077299704627

#print axioms prime_60757627776778111165669
end A154258.OptimalPrimeGraph
