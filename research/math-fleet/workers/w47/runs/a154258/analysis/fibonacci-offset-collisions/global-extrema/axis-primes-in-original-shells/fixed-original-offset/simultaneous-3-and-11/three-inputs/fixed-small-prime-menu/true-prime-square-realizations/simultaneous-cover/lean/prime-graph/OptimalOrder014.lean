import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder006
import OptimalOrder007
import OptimalOrder008
import OptimalOrder013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_885237297839452583239 : Nat.Prime 885237297839452583239 := by
  apply prime_from_factor_list (F:=885237297839452583238) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,29,73,9901,7038960610369] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_73
    · exact prime_9901
    · exact prime_7038960610369
  · exact power_one (lowBits 72 885237297839452583238) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 885237297839452583239, ((3 : ZMod 885237297839452583239)^(885237297839452583238/2)-1)*v=1 :=
      unit_check 885237297839452583239 3 (885237297839452583238/2) 442618648919726291619 (lowBits 72 (885237297839452583238/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 885237297839452583239, ((3 : ZMod 885237297839452583239)^(885237297839452583238/3)-1)*v=1 :=
      unit_check 885237297839452583239 3 (885237297839452583238/3) 189369813598255787942 (lowBits 72 (885237297839452583238/3)) (by decide +kernel) (by decide +kernel)
    have check_29 : ∃ v : ZMod 885237297839452583239, ((3 : ZMod 885237297839452583239)^(885237297839452583238/29)-1)*v=1 :=
      unit_check 885237297839452583239 3 (885237297839452583238/29) 482200000168741606328 (lowBits 72 (885237297839452583238/29)) (by decide +kernel) (by decide +kernel)
    have check_73 : ∃ v : ZMod 885237297839452583239, ((3 : ZMod 885237297839452583239)^(885237297839452583238/73)-1)*v=1 :=
      unit_check 885237297839452583239 3 (885237297839452583238/73) 381364308636744977337 (lowBits 72 (885237297839452583238/73)) (by decide +kernel) (by decide +kernel)
    have check_9901 : ∃ v : ZMod 885237297839452583239, ((3 : ZMod 885237297839452583239)^(885237297839452583238/9901)-1)*v=1 :=
      unit_check 885237297839452583239 3 (885237297839452583238/9901) 237900573630312570780 (lowBits 72 (885237297839452583238/9901)) (by decide +kernel) (by decide +kernel)
    have check_7038960610369 : ∃ v : ZMod 885237297839452583239, ((3 : ZMod 885237297839452583239)^(885237297839452583238/7038960610369)-1)*v=1 :=
      unit_check 885237297839452583239 3 (885237297839452583238/7038960610369) 833788752131253173064 (lowBits 72 (885237297839452583238/7038960610369)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_29
    · exact check_73
    · exact check_9901
    · exact check_7038960610369

#print axioms prime_885237297839452583239
end A154258.OptimalPrimeGraph
