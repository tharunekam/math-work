import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder009
import OptimalOrder012

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_7038960610369 : Nat.Prime 7038960610369 := by
  apply prime_from_factor_list (F:=7038960610368) (w:=11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,3,19,1929539641] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_1929539641
  · exact power_one (lowBits 45 7038960610368) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 7038960610369, ((11 : ZMod 7038960610369)^(7038960610368/2)-1)*v=1 :=
      unit_check 7038960610369 11 (7038960610368/2) 3519480305184 (lowBits 45 (7038960610368/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 7038960610369, ((11 : ZMod 7038960610369)^(7038960610368/3)-1)*v=1 :=
      unit_check 7038960610369 11 (7038960610368/3) 4521527113708 (lowBits 45 (7038960610368/3)) (by decide +kernel) (by decide +kernel)
    have check_19 : ∃ v : ZMod 7038960610369, ((11 : ZMod 7038960610369)^(7038960610368/19)-1)*v=1 :=
      unit_check 7038960610369 11 (7038960610368/19) 5339784850057 (lowBits 45 (7038960610368/19)) (by decide +kernel) (by decide +kernel)
    have check_1929539641 : ∃ v : ZMod 7038960610369, ((11 : ZMod 7038960610369)^(7038960610368/1929539641)-1)*v=1 :=
      unit_check 7038960610369 11 (7038960610368/1929539641) 6392964058322 (lowBits 45 (7038960610368/1929539641)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_19
    · exact check_1929539641

#print axioms prime_7038960610369
end A154258.OptimalPrimeGraph
