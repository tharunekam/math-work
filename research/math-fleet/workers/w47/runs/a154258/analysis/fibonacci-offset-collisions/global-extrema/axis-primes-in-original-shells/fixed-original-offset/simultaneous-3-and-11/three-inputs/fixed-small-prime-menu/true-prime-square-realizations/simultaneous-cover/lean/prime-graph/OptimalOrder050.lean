import ElementaryOrder
import OptimalOrder001
import OptimalOrder020
import OptimalOrder006
import OptimalOrder047
import OptimalOrder049

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1705076383874459963 : Nat.Prime 1705076383874459963 := by
  apply prime_from_factor_list (F:=1705076383874459962) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,23,29,2063,619567718761] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_23
    · exact prime_29
    · exact prime_2063
    · exact prime_619567718761
  · exact power_one (lowBits 63 1705076383874459962) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1705076383874459963, ((2 : ZMod 1705076383874459963)^(1705076383874459962/2)-1)*v=1 :=
      unit_check 1705076383874459963 2 (1705076383874459962/2) 852538191937229981 (lowBits 63 (1705076383874459962/2)) (by decide +kernel) (by decide +kernel)
    have check_23 : ∃ v : ZMod 1705076383874459963, ((2 : ZMod 1705076383874459963)^(1705076383874459962/23)-1)*v=1 :=
      unit_check 1705076383874459963 2 (1705076383874459962/23) 308047077786087815 (lowBits 63 (1705076383874459962/23)) (by decide +kernel) (by decide +kernel)
    have check_29 : ∃ v : ZMod 1705076383874459963, ((2 : ZMod 1705076383874459963)^(1705076383874459962/29)-1)*v=1 :=
      unit_check 1705076383874459963 2 (1705076383874459962/29) 1050003573196560947 (lowBits 63 (1705076383874459962/29)) (by decide +kernel) (by decide +kernel)
    have check_2063 : ∃ v : ZMod 1705076383874459963, ((2 : ZMod 1705076383874459963)^(1705076383874459962/2063)-1)*v=1 :=
      unit_check 1705076383874459963 2 (1705076383874459962/2063) 815422040956612878 (lowBits 63 (1705076383874459962/2063)) (by decide +kernel) (by decide +kernel)
    have check_619567718761 : ∃ v : ZMod 1705076383874459963, ((2 : ZMod 1705076383874459963)^(1705076383874459962/619567718761)-1)*v=1 :=
      unit_check 1705076383874459963 2 (1705076383874459962/619567718761) 1396188844850675427 (lowBits 63 (1705076383874459962/619567718761)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_23
    · exact check_29
    · exact check_2063
    · exact check_619567718761

#print axioms prime_1705076383874459963
end A154258.OptimalPrimeGraph
