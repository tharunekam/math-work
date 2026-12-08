import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder101

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1977050163989261604936177269 : Nat.Prime 1977050163989261604936177269 := by
  apply prime_from_factor_list (F:=1977050163989261604936177268) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,7,7,10086990632598273494572333] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_10086990632598273494572333
  · exact power_one (lowBits 93 1977050163989261604936177268) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1977050163989261604936177269, ((2 : ZMod 1977050163989261604936177269)^(1977050163989261604936177268/2)-1)*v=1 :=
      unit_check 1977050163989261604936177269 2 (1977050163989261604936177268/2) 988525081994630802468088634 (lowBits 93 (1977050163989261604936177268/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 1977050163989261604936177269, ((2 : ZMod 1977050163989261604936177269)^(1977050163989261604936177268/7)-1)*v=1 :=
      unit_check 1977050163989261604936177269 2 (1977050163989261604936177268/7) 1753396160315919373923397123 (lowBits 93 (1977050163989261604936177268/7)) (by decide +kernel) (by decide +kernel)
    have check_10086990632598273494572333 : ∃ v : ZMod 1977050163989261604936177269, ((2 : ZMod 1977050163989261604936177269)^(1977050163989261604936177268/10086990632598273494572333)-1)*v=1 :=
      unit_check 1977050163989261604936177269 2 (1977050163989261604936177268/10086990632598273494572333) 1749127366033472161433360070 (lowBits 93 (1977050163989261604936177268/10086990632598273494572333)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_7
    · exact check_7
    · exact check_10086990632598273494572333

#print axioms prime_1977050163989261604936177269
end A154258.OptimalPrimeGraph
