import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder010
import OptimalOrder214

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_6147531496001197 : Nat.Prime 6147531496001197 := by
  apply prime_from_factor_list (F:=6147531496001196) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,3,3,3,7,7,387221686571] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_387221686571
  · exact power_one (lowBits 55 6147531496001196) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 6147531496001197, ((2 : ZMod 6147531496001197)^(6147531496001196/2)-1)*v=1 :=
      unit_check 6147531496001197 2 (6147531496001196/2) 3073765748000598 (lowBits 55 (6147531496001196/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 6147531496001197, ((2 : ZMod 6147531496001197)^(6147531496001196/3)-1)*v=1 :=
      unit_check 6147531496001197 2 (6147531496001196/3) 499551658799823 (lowBits 55 (6147531496001196/3)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 6147531496001197, ((2 : ZMod 6147531496001197)^(6147531496001196/7)-1)*v=1 :=
      unit_check 6147531496001197 2 (6147531496001196/7) 1767316002767706 (lowBits 55 (6147531496001196/7)) (by decide +kernel) (by decide +kernel)
    have check_387221686571 : ∃ v : ZMod 6147531496001197, ((2 : ZMod 6147531496001197)^(6147531496001196/387221686571)-1)*v=1 :=
      unit_check 6147531496001197 2 (6147531496001196/387221686571) 1865350516335305 (lowBits 55 (6147531496001196/387221686571)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_3
    · exact check_3
    · exact check_7
    · exact check_7
    · exact check_387221686571

#print axioms prime_6147531496001197
end A154258.OptimalPrimeGraph
