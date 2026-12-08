import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder194

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_193343773127 : Nat.Prime 193343773127 := by
  apply prime_from_factor_list (F:=193343773126) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,7,13810269509] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13810269509
  · exact power_one (lowBits 40 193343773126) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 193343773127, ((5 : ZMod 193343773127)^(193343773126/2)-1)*v=1 :=
      unit_check 193343773127 5 (193343773126/2) 96671886563 (lowBits 40 (193343773126/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 193343773127, ((5 : ZMod 193343773127)^(193343773126/7)-1)*v=1 :=
      unit_check 193343773127 5 (193343773126/7) 72152557477 (lowBits 40 (193343773126/7)) (by decide +kernel) (by decide +kernel)
    have check_13810269509 : ∃ v : ZMod 193343773127, ((5 : ZMod 193343773127)^(193343773126/13810269509)-1)*v=1 :=
      unit_check 193343773127 5 (193343773126/13810269509) 66623101701 (lowBits 40 (193343773126/13810269509)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_7
    · exact check_13810269509

#print axioms prime_193343773127
end A154258.OptimalPrimeGraph
