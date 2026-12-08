import ElementaryOrder
import SixOrder001
import SixOrder014
import SixOrder015
import SixOrder016
import SixOrder019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_66919599445303531583 : Nat.Prime 66919599445303531583 := by
  apply prime_from_factor_list (F:=66919599445303531582) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,31,73,1553,9520665950569] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_31
    · exact prime_73
    · exact prime_1553
    · exact prime_9520665950569
  · exact power_one (lowBits 68 66919599445303531582) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 66919599445303531583, ((5 : ZMod 66919599445303531583)^(66919599445303531582/2)-1)*v=1 :=
      unit_check 66919599445303531583 5 (66919599445303531582/2) 33459799722651765791 (lowBits 68 (66919599445303531582/2)) (by decide +kernel) (by decide +kernel)
    have check_31 : ∃ v : ZMod 66919599445303531583, ((5 : ZMod 66919599445303531583)^(66919599445303531582/31)-1)*v=1 :=
      unit_check 66919599445303531583 5 (66919599445303531582/31) 9390856836364729616 (lowBits 68 (66919599445303531582/31)) (by decide +kernel) (by decide +kernel)
    have check_73 : ∃ v : ZMod 66919599445303531583, ((5 : ZMod 66919599445303531583)^(66919599445303531582/73)-1)*v=1 :=
      unit_check 66919599445303531583 5 (66919599445303531582/73) 32228851554760553998 (lowBits 68 (66919599445303531582/73)) (by decide +kernel) (by decide +kernel)
    have check_1553 : ∃ v : ZMod 66919599445303531583, ((5 : ZMod 66919599445303531583)^(66919599445303531582/1553)-1)*v=1 :=
      unit_check 66919599445303531583 5 (66919599445303531582/1553) 18430159903332459108 (lowBits 68 (66919599445303531582/1553)) (by decide +kernel) (by decide +kernel)
    have check_9520665950569 : ∃ v : ZMod 66919599445303531583, ((5 : ZMod 66919599445303531583)^(66919599445303531582/9520665950569)-1)*v=1 :=
      unit_check 66919599445303531583 5 (66919599445303531582/9520665950569) 4715729125423678363 (lowBits 68 (66919599445303531582/9520665950569)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_31
    · exact check_73
    · exact check_1553
    · exact check_9520665950569

#print axioms prime_66919599445303531583
end A154258.SixPrimeGraph
