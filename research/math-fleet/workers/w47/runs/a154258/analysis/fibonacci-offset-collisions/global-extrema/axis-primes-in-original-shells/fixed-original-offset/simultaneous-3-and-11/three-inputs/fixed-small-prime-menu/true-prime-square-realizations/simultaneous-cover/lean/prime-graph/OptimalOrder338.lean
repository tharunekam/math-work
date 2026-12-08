import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder010
import OptimalOrder337

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_7327608961802014531214773 : Nat.Prime 7327608961802014531214773 := by
  apply prime_from_factor_list (F:=7327608961802014531214772) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,7,87233440021452553943033] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_87233440021452553943033
  · exact power_one (lowBits 85 7327608961802014531214772) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 7327608961802014531214773, ((2 : ZMod 7327608961802014531214773)^(7327608961802014531214772/2)-1)*v=1 :=
      unit_check 7327608961802014531214773 2 (7327608961802014531214772/2) 3663804480901007265607386 (lowBits 85 (7327608961802014531214772/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 7327608961802014531214773, ((2 : ZMod 7327608961802014531214773)^(7327608961802014531214772/3)-1)*v=1 :=
      unit_check 7327608961802014531214773 2 (7327608961802014531214772/3) 6822861199043399845505331 (lowBits 85 (7327608961802014531214772/3)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 7327608961802014531214773, ((2 : ZMod 7327608961802014531214773)^(7327608961802014531214772/7)-1)*v=1 :=
      unit_check 7327608961802014531214773 2 (7327608961802014531214772/7) 1758244392386802399635916 (lowBits 85 (7327608961802014531214772/7)) (by decide +kernel) (by decide +kernel)
    have check_87233440021452553943033 : ∃ v : ZMod 7327608961802014531214773, ((2 : ZMod 7327608961802014531214773)^(7327608961802014531214772/87233440021452553943033)-1)*v=1 :=
      unit_check 7327608961802014531214773 2 (7327608961802014531214772/87233440021452553943033) 3658992660479340395417975 (lowBits 85 (7327608961802014531214772/87233440021452553943033)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_7
    · exact check_87233440021452553943033

#print axioms prime_7327608961802014531214773
end A154258.OptimalPrimeGraph
