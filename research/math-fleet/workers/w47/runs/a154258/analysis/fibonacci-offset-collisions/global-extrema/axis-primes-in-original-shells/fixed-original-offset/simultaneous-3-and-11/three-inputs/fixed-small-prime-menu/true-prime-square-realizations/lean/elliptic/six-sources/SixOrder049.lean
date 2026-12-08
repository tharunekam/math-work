import ElementaryOrder
import SixOrder001
import SixOrder032
import SixOrder048

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_515851766153 : Nat.Prime 515851766153 := by
  apply prime_from_factor_list (F:=515851766152) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,1861,34648829] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1861
    · exact prime_34648829
  · exact power_one (lowBits 41 515851766152) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 515851766153, ((3 : ZMod 515851766153)^(515851766152/2)-1)*v=1 :=
      unit_check 515851766153 3 (515851766152/2) 257925883076 (lowBits 41 (515851766152/2)) (by decide +kernel) (by decide +kernel)
    have check_1861 : ∃ v : ZMod 515851766153, ((3 : ZMod 515851766153)^(515851766152/1861)-1)*v=1 :=
      unit_check 515851766153 3 (515851766152/1861) 123383076616 (lowBits 41 (515851766152/1861)) (by decide +kernel) (by decide +kernel)
    have check_34648829 : ∃ v : ZMod 515851766153, ((3 : ZMod 515851766153)^(515851766152/34648829)-1)*v=1 :=
      unit_check 515851766153 3 (515851766152/34648829) 237655763879 (lowBits 41 (515851766152/34648829)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_1861
    · exact check_34648829

#print axioms prime_515851766153
end A154258.SixPrimeGraph
