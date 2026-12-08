import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder010
import OptimalOrder009
import OptimalOrder096
import OptimalOrder100

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_10086990632598273494572333 : Nat.Prime 10086990632598273494572333 := by
  apply prime_from_factor_list (F:=10086990632598273494572332) (w:=15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,3,7,19,61,34536445733864283299] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_61
    · exact prime_34536445733864283299
  · exact power_one (lowBits 86 10086990632598273494572332) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 10086990632598273494572333, ((15 : ZMod 10086990632598273494572333)^(10086990632598273494572332/2)-1)*v=1 :=
      unit_check 10086990632598273494572333 15 (10086990632598273494572332/2) 5043495316299136747286166 (lowBits 86 (10086990632598273494572332/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 10086990632598273494572333, ((15 : ZMod 10086990632598273494572333)^(10086990632598273494572332/3)-1)*v=1 :=
      unit_check 10086990632598273494572333 15 (10086990632598273494572332/3) 4795406884850392357901400 (lowBits 86 (10086990632598273494572332/3)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 10086990632598273494572333, ((15 : ZMod 10086990632598273494572333)^(10086990632598273494572332/7)-1)*v=1 :=
      unit_check 10086990632598273494572333 15 (10086990632598273494572332/7) 8041303107910852862442212 (lowBits 86 (10086990632598273494572332/7)) (by decide +kernel) (by decide +kernel)
    have check_19 : ∃ v : ZMod 10086990632598273494572333, ((15 : ZMod 10086990632598273494572333)^(10086990632598273494572332/19)-1)*v=1 :=
      unit_check 10086990632598273494572333 15 (10086990632598273494572332/19) 647188623469459860357636 (lowBits 86 (10086990632598273494572332/19)) (by decide +kernel) (by decide +kernel)
    have check_61 : ∃ v : ZMod 10086990632598273494572333, ((15 : ZMod 10086990632598273494572333)^(10086990632598273494572332/61)-1)*v=1 :=
      unit_check 10086990632598273494572333 15 (10086990632598273494572332/61) 8454304251856805457096516 (lowBits 86 (10086990632598273494572332/61)) (by decide +kernel) (by decide +kernel)
    have check_34536445733864283299 : ∃ v : ZMod 10086990632598273494572333, ((15 : ZMod 10086990632598273494572333)^(10086990632598273494572332/34536445733864283299)-1)*v=1 :=
      unit_check 10086990632598273494572333 15 (10086990632598273494572332/34536445733864283299) 6051855315576376077460764 (lowBits 86 (10086990632598273494572332/34536445733864283299)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_7
    · exact check_19
    · exact check_61
    · exact check_34536445733864283299

#print axioms prime_10086990632598273494572333
end A154258.OptimalPrimeGraph
