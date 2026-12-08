import ElementaryOrder
import OptimalOrder001
import OptimalOrder498
import OptimalOrder505

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_3735450590534734812613193 : Nat.Prime 3735450590534734812613193 := by
  apply prime_from_factor_list (F:=3735450590534734812613192) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,4591,101705799132398573639] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_4591
    · exact prime_101705799132398573639
  · exact power_one (lowBits 84 3735450590534734812613192) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 3735450590534734812613193, ((3 : ZMod 3735450590534734812613193)^(3735450590534734812613192/2)-1)*v=1 :=
      unit_check 3735450590534734812613193 3 (3735450590534734812613192/2) 1867725295267367406306596 (lowBits 84 (3735450590534734812613192/2)) (by decide +kernel) (by decide +kernel)
    have check_4591 : ∃ v : ZMod 3735450590534734812613193, ((3 : ZMod 3735450590534734812613193)^(3735450590534734812613192/4591)-1)*v=1 :=
      unit_check 3735450590534734812613193 3 (3735450590534734812613192/4591) 1784723390559960008831316 (lowBits 84 (3735450590534734812613192/4591)) (by decide +kernel) (by decide +kernel)
    have check_101705799132398573639 : ∃ v : ZMod 3735450590534734812613193, ((3 : ZMod 3735450590534734812613193)^(3735450590534734812613192/101705799132398573639)-1)*v=1 :=
      unit_check 3735450590534734812613193 3 (3735450590534734812613192/101705799132398573639) 2128826239310867989907059 (lowBits 84 (3735450590534734812613192/101705799132398573639)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_4591
    · exact check_101705799132398573639

#print axioms prime_3735450590534734812613193
end A154258.OptimalPrimeGraph
