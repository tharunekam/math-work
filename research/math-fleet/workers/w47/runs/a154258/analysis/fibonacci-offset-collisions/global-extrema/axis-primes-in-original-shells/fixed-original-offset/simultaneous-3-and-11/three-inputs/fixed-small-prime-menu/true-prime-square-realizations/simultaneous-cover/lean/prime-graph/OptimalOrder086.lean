import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder083
import OptimalOrder084
import OptimalOrder085

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1205142075311006362721749 : Nat.Prime 1205142075311006362721749 := by
  apply prime_from_factor_list (F:=1177073132964) (w:=691072888529918640833156) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,41,47,50902661] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_47
    · exact prime_50902661
  · exact power_one (lowBits 43 1177073132964) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1205142075311006362721749, ((691072888529918640833156 : ZMod 1205142075311006362721749)^(1177073132964/2)-1)*v=1 :=
      unit_check 1205142075311006362721749 691072888529918640833156 (1177073132964/2) 602571037655503181360874 (lowBits 43 (1177073132964/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1205142075311006362721749, ((691072888529918640833156 : ZMod 1205142075311006362721749)^(1177073132964/3)-1)*v=1 :=
      unit_check 1205142075311006362721749 691072888529918640833156 (1177073132964/3) 146679091646655949840094 (lowBits 43 (1177073132964/3)) (by decide +kernel) (by decide +kernel)
    have check_41 : ∃ v : ZMod 1205142075311006362721749, ((691072888529918640833156 : ZMod 1205142075311006362721749)^(1177073132964/41)-1)*v=1 :=
      unit_check 1205142075311006362721749 691072888529918640833156 (1177073132964/41) 474382309537593361717344 (lowBits 43 (1177073132964/41)) (by decide +kernel) (by decide +kernel)
    have check_47 : ∃ v : ZMod 1205142075311006362721749, ((691072888529918640833156 : ZMod 1205142075311006362721749)^(1177073132964/47)-1)*v=1 :=
      unit_check 1205142075311006362721749 691072888529918640833156 (1177073132964/47) 697060866385936202700058 (lowBits 43 (1177073132964/47)) (by decide +kernel) (by decide +kernel)
    have check_50902661 : ∃ v : ZMod 1205142075311006362721749, ((691072888529918640833156 : ZMod 1205142075311006362721749)^(1177073132964/50902661)-1)*v=1 :=
      unit_check 1205142075311006362721749 691072888529918640833156 (1177073132964/50902661) 448057766978169981817520 (lowBits 43 (1177073132964/50902661)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_41
    · exact check_47
    · exact check_50902661

#print axioms prime_1205142075311006362721749
end A154258.OptimalPrimeGraph
