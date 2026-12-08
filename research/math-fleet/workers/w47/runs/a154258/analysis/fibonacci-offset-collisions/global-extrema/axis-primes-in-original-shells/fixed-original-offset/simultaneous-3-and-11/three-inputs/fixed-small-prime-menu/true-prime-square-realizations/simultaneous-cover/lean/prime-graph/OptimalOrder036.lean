import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder010
import OptimalOrder034
import OptimalOrder035

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_74645296053449076835844161 : Nat.Prime 74645296053449076835844161 := by
  apply prime_from_factor_list (F:=492786669117120) (w:=28226551694575757424178898) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,3,5,7,829,88457599] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_829
    · exact prime_88457599
  · exact power_one (lowBits 51 492786669117120) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 74645296053449076835844161, ((28226551694575757424178898 : ZMod 74645296053449076835844161)^(492786669117120/2)-1)*v=1 :=
      unit_check 74645296053449076835844161 28226551694575757424178898 (492786669117120/2) 37322648026724538417922080 (lowBits 51 (492786669117120/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 74645296053449076835844161, ((28226551694575757424178898 : ZMod 74645296053449076835844161)^(492786669117120/3)-1)*v=1 :=
      unit_check 74645296053449076835844161 28226551694575757424178898 (492786669117120/3) 63578581204968905298019609 (lowBits 51 (492786669117120/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 74645296053449076835844161, ((28226551694575757424178898 : ZMod 74645296053449076835844161)^(492786669117120/5)-1)*v=1 :=
      unit_check 74645296053449076835844161 28226551694575757424178898 (492786669117120/5) 12283972619280666263744831 (lowBits 51 (492786669117120/5)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 74645296053449076835844161, ((28226551694575757424178898 : ZMod 74645296053449076835844161)^(492786669117120/7)-1)*v=1 :=
      unit_check 74645296053449076835844161 28226551694575757424178898 (492786669117120/7) 5275864125495558836362803 (lowBits 51 (492786669117120/7)) (by decide +kernel) (by decide +kernel)
    have check_829 : ∃ v : ZMod 74645296053449076835844161, ((28226551694575757424178898 : ZMod 74645296053449076835844161)^(492786669117120/829)-1)*v=1 :=
      unit_check 74645296053449076835844161 28226551694575757424178898 (492786669117120/829) 46284152784674379084433341 (lowBits 51 (492786669117120/829)) (by decide +kernel) (by decide +kernel)
    have check_88457599 : ∃ v : ZMod 74645296053449076835844161, ((28226551694575757424178898 : ZMod 74645296053449076835844161)^(492786669117120/88457599)-1)*v=1 :=
      unit_check 74645296053449076835844161 28226551694575757424178898 (492786669117120/88457599) 40235208842966529594332441 (lowBits 51 (492786669117120/88457599)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_7
    · exact check_829
    · exact check_88457599

#print axioms prime_74645296053449076835844161
end A154258.OptimalPrimeGraph
