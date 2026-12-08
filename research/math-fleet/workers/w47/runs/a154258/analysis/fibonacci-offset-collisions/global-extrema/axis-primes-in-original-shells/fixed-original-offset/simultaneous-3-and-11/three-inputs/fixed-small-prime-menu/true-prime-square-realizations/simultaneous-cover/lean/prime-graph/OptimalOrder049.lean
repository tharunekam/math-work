import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder011
import OptimalOrder048

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_619567718761 : Nat.Prime 619567718761 := by
  apply prime_from_factor_list (F:=4142520) (w:=352378611944) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,3,3,5,37,311] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_311
  · exact power_one (lowBits 24 4142520) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 619567718761, ((352378611944 : ZMod 619567718761)^(4142520/2)-1)*v=1 :=
      unit_check 619567718761 352378611944 (4142520/2) 309783859380 (lowBits 24 (4142520/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 619567718761, ((352378611944 : ZMod 619567718761)^(4142520/3)-1)*v=1 :=
      unit_check 619567718761 352378611944 (4142520/3) 148635664808 (lowBits 24 (4142520/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 619567718761, ((352378611944 : ZMod 619567718761)^(4142520/5)-1)*v=1 :=
      unit_check 619567718761 352378611944 (4142520/5) 391412718145 (lowBits 24 (4142520/5)) (by decide +kernel) (by decide +kernel)
    have check_37 : ∃ v : ZMod 619567718761, ((352378611944 : ZMod 619567718761)^(4142520/37)-1)*v=1 :=
      unit_check 619567718761 352378611944 (4142520/37) 198112313799 (lowBits 24 (4142520/37)) (by decide +kernel) (by decide +kernel)
    have check_311 : ∃ v : ZMod 619567718761, ((352378611944 : ZMod 619567718761)^(4142520/311)-1)*v=1 :=
      unit_check 619567718761 352378611944 (4142520/311) 384977709234 (lowBits 24 (4142520/311)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_5
    · exact check_37
    · exact check_311

#print axioms prime_619567718761
end A154258.OptimalPrimeGraph
