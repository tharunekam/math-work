import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder010
import OptimalOrder460

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_2131891622701 : Nat.Prime 2131891622701 := by
  apply prime_from_factor_list (F:=2454900) (w:=1571656419806) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,5,5,7,7,167] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_167
  · exact power_one (lowBits 24 2454900) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 2131891622701, ((1571656419806 : ZMod 2131891622701)^(2454900/2)-1)*v=1 :=
      unit_check 2131891622701 1571656419806 (2454900/2) 1065945811350 (lowBits 24 (2454900/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 2131891622701, ((1571656419806 : ZMod 2131891622701)^(2454900/3)-1)*v=1 :=
      unit_check 2131891622701 1571656419806 (2454900/3) 594047401488 (lowBits 24 (2454900/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 2131891622701, ((1571656419806 : ZMod 2131891622701)^(2454900/5)-1)*v=1 :=
      unit_check 2131891622701 1571656419806 (2454900/5) 276283201180 (lowBits 24 (2454900/5)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 2131891622701, ((1571656419806 : ZMod 2131891622701)^(2454900/7)-1)*v=1 :=
      unit_check 2131891622701 1571656419806 (2454900/7) 1091103395018 (lowBits 24 (2454900/7)) (by decide +kernel) (by decide +kernel)
    have check_167 : ∃ v : ZMod 2131891622701, ((1571656419806 : ZMod 2131891622701)^(2454900/167)-1)*v=1 :=
      unit_check 2131891622701 1571656419806 (2454900/167) 974753260394 (lowBits 24 (2454900/167)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_5
    · exact check_7
    · exact check_7
    · exact check_167

#print axioms prime_2131891622701
end A154258.OptimalPrimeGraph
