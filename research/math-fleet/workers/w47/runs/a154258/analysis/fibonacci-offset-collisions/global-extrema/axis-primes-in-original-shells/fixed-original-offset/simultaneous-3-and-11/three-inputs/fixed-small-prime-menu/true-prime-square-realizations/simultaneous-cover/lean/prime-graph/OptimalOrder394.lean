import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder010
import OptimalOrder263
import OptimalOrder393

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_359402315549432181153793 : Nat.Prime 359402315549432181153793 := by
  apply prime_from_factor_list (F:=162076798722048) (w:=42856403296951643042083) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,67,14061667] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_67
    · exact prime_14061667
  · exact power_one (lowBits 50 162076798722048) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 359402315549432181153793, ((42856403296951643042083 : ZMod 359402315549432181153793)^(162076798722048/2)-1)*v=1 :=
      unit_check 359402315549432181153793 42856403296951643042083 (162076798722048/2) 179701157774716090576896 (lowBits 50 (162076798722048/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 359402315549432181153793, ((42856403296951643042083 : ZMod 359402315549432181153793)^(162076798722048/3)-1)*v=1 :=
      unit_check 359402315549432181153793 42856403296951643042083 (162076798722048/3) 148149206336435868784040 (lowBits 50 (162076798722048/3)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 359402315549432181153793, ((42856403296951643042083 : ZMod 359402315549432181153793)^(162076798722048/7)-1)*v=1 :=
      unit_check 359402315549432181153793 42856403296951643042083 (162076798722048/7) 276476071514439014843178 (lowBits 50 (162076798722048/7)) (by decide +kernel) (by decide +kernel)
    have check_67 : ∃ v : ZMod 359402315549432181153793, ((42856403296951643042083 : ZMod 359402315549432181153793)^(162076798722048/67)-1)*v=1 :=
      unit_check 359402315549432181153793 42856403296951643042083 (162076798722048/67) 56178094022236347693651 (lowBits 50 (162076798722048/67)) (by decide +kernel) (by decide +kernel)
    have check_14061667 : ∃ v : ZMod 359402315549432181153793, ((42856403296951643042083 : ZMod 359402315549432181153793)^(162076798722048/14061667)-1)*v=1 :=
      unit_check 359402315549432181153793 42856403296951643042083 (162076798722048/14061667) 123796780834203082941715 (lowBits 50 (162076798722048/14061667)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_7
    · exact check_67
    · exact check_14061667

#print axioms prime_359402315549432181153793
end A154258.OptimalPrimeGraph
