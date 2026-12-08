import ElementaryOrder
import OptimalOrder001
import OptimalOrder061
import OptimalOrder062

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_149505563 : Nat.Prime 149505563 := by
  apply prime_from_factor_list (F:=149505562) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,173,432097] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_173
    · exact prime_432097
  · exact power_one (lowBits 30 149505562) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 149505563, ((2 : ZMod 149505563)^(149505562/2)-1)*v=1 :=
      unit_check 149505563 2 (149505562/2) 74752781 (lowBits 30 (149505562/2)) (by decide +kernel) (by decide +kernel)
    have check_173 : ∃ v : ZMod 149505563, ((2 : ZMod 149505563)^(149505562/173)-1)*v=1 :=
      unit_check 149505563 2 (149505562/173) 103432467 (lowBits 30 (149505562/173)) (by decide +kernel) (by decide +kernel)
    have check_432097 : ∃ v : ZMod 149505563, ((2 : ZMod 149505563)^(149505562/432097)-1)*v=1 :=
      unit_check 149505563 2 (149505562/432097) 24071482 (lowBits 30 (149505562/432097)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_173
    · exact check_432097

#print axioms prime_149505563
end A154258.OptimalPrimeGraph
