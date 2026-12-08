import ElementaryOrder
import OptimalOrder001
import OptimalOrder009
import OptimalOrder021
import OptimalOrder265

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_361363319 : Nat.Prime 361363319 := by
  apply prime_from_factor_list (F:=199538) (w:=241115787) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,19,59,89] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_19
    · exact prime_59
    · exact prime_89
  · exact power_one (lowBits 20 199538) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 361363319, ((241115787 : ZMod 361363319)^(199538/2)-1)*v=1 :=
      unit_check 361363319 241115787 (199538/2) 180681659 (lowBits 20 (199538/2)) (by decide +kernel) (by decide +kernel)
    have check_19 : ∃ v : ZMod 361363319, ((241115787 : ZMod 361363319)^(199538/19)-1)*v=1 :=
      unit_check 361363319 241115787 (199538/19) 319583589 (lowBits 20 (199538/19)) (by decide +kernel) (by decide +kernel)
    have check_59 : ∃ v : ZMod 361363319, ((241115787 : ZMod 361363319)^(199538/59)-1)*v=1 :=
      unit_check 361363319 241115787 (199538/59) 91350003 (lowBits 20 (199538/59)) (by decide +kernel) (by decide +kernel)
    have check_89 : ∃ v : ZMod 361363319, ((241115787 : ZMod 361363319)^(199538/89)-1)*v=1 :=
      unit_check 361363319 241115787 (199538/89) 14237167 (lowBits 20 (199538/89)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_19
    · exact check_59
    · exact check_89

#print axioms prime_361363319
end A154258.OptimalPrimeGraph
