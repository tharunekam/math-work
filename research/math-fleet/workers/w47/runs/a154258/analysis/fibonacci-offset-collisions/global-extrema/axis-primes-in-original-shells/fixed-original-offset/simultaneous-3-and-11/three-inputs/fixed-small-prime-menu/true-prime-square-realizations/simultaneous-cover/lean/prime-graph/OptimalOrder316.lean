import ElementaryOrder
import OptimalOrder001
import OptimalOrder315

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_7971553446364734377627207 : Nat.Prime 7971553446364734377627207 := by
  apply prime_from_factor_list (F:=7971553446364734377627206) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3985776723182367188813603] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact prime_2
    · exact prime_3985776723182367188813603
  · exact power_one (lowBits 85 7971553446364734377627206) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 7971553446364734377627207, ((5 : ZMod 7971553446364734377627207)^(7971553446364734377627206/2)-1)*v=1 :=
      unit_check 7971553446364734377627207 5 (7971553446364734377627206/2) 3985776723182367188813603 (lowBits 85 (7971553446364734377627206/2)) (by decide +kernel) (by decide +kernel)
    have check_3985776723182367188813603 : ∃ v : ZMod 7971553446364734377627207, ((5 : ZMod 7971553446364734377627207)^(7971553446364734377627206/3985776723182367188813603)-1)*v=1 :=
      unit_check 7971553446364734377627207 5 (7971553446364734377627206/3985776723182367188813603) 332148060265197265734467 (lowBits 85 (7971553446364734377627206/3985776723182367188813603)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact check_2
    · exact check_3985776723182367188813603

#print axioms prime_7971553446364734377627207
end A154258.OptimalPrimeGraph
