import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder187

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1905067613 : Nat.Prime 1905067613 := by
  apply prime_from_factor_list (F:=51268) (w:=358798613) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,7,1831] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1831
  · exact power_one (lowBits 18 51268) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1905067613, ((358798613 : ZMod 1905067613)^(51268/2)-1)*v=1 :=
      unit_check 1905067613 358798613 (51268/2) 952533806 (lowBits 18 (51268/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 1905067613, ((358798613 : ZMod 1905067613)^(51268/7)-1)*v=1 :=
      unit_check 1905067613 358798613 (51268/7) 117453814 (lowBits 18 (51268/7)) (by decide +kernel) (by decide +kernel)
    have check_1831 : ∃ v : ZMod 1905067613, ((358798613 : ZMod 1905067613)^(51268/1831)-1)*v=1 :=
      unit_check 1905067613 358798613 (51268/1831) 1760133681 (lowBits 18 (51268/1831)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_7
    · exact check_1831

#print axioms prime_1905067613
end A154258.OptimalPrimeGraph
