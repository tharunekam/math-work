import ElementaryOrder
import OptimalOrder001
import OptimalOrder111
import OptimalOrder266

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_87449923199 : Nat.Prime 87449923199 := by
  apply prime_from_factor_list (F:=87449923198) (w:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,11,11,361363319] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_11
    · exact prime_11
    · exact prime_361363319
  · exact power_one (lowBits 39 87449923198) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 87449923199, ((7 : ZMod 87449923199)^(87449923198/2)-1)*v=1 :=
      unit_check 87449923199 7 (87449923198/2) 43724961599 (lowBits 39 (87449923198/2)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 87449923199, ((7 : ZMod 87449923199)^(87449923198/11)-1)*v=1 :=
      unit_check 87449923199 7 (87449923198/11) 19873107843 (lowBits 39 (87449923198/11)) (by decide +kernel) (by decide +kernel)
    have check_361363319 : ∃ v : ZMod 87449923199, ((7 : ZMod 87449923199)^(87449923198/361363319)-1)*v=1 :=
      unit_check 87449923199 7 (87449923198/361363319) 16692637594 (lowBits 39 (87449923198/361363319)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_11
    · exact check_11
    · exact check_361363319

#print axioms prime_87449923199
end A154258.OptimalPrimeGraph
