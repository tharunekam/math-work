import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder230
import OptimalOrder231

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_8653813547 : Nat.Prime 8653813547 := by
  apply prime_from_factor_list (F:=8653813546) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,7,463,1335053] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_7
    · exact prime_463
    · exact prime_1335053
  · exact power_one (lowBits 36 8653813546) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 8653813547, ((5 : ZMod 8653813547)^(8653813546/2)-1)*v=1 :=
      unit_check 8653813547 5 (8653813546/2) 4326906773 (lowBits 36 (8653813546/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 8653813547, ((5 : ZMod 8653813547)^(8653813546/7)-1)*v=1 :=
      unit_check 8653813547 5 (8653813546/7) 635362456 (lowBits 36 (8653813546/7)) (by decide +kernel) (by decide +kernel)
    have check_463 : ∃ v : ZMod 8653813547, ((5 : ZMod 8653813547)^(8653813546/463)-1)*v=1 :=
      unit_check 8653813547 5 (8653813546/463) 7187184344 (lowBits 36 (8653813546/463)) (by decide +kernel) (by decide +kernel)
    have check_1335053 : ∃ v : ZMod 8653813547, ((5 : ZMod 8653813547)^(8653813546/1335053)-1)*v=1 :=
      unit_check 8653813547 5 (8653813546/1335053) 8081052800 (lowBits 36 (8653813546/1335053)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_7
    · exact check_463
    · exact check_1335053

#print axioms prime_8653813547
end A154258.OptimalPrimeGraph
