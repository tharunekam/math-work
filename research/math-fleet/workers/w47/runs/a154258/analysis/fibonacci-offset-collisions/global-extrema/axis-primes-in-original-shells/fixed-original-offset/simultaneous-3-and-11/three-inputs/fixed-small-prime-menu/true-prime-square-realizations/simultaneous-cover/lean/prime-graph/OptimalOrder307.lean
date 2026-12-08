import ElementaryOrder
import OptimalOrder001
import OptimalOrder305
import OptimalOrder306

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1189367077299704627 : Nat.Prime 1189367077299704627 := by
  apply prime_from_factor_list (F:=31392043322) (w:=872682385967987080) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,137483,114167] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_137483
    · exact prime_114167
  · exact power_one (lowBits 37 31392043322) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1189367077299704627, ((872682385967987080 : ZMod 1189367077299704627)^(31392043322/2)-1)*v=1 :=
      unit_check 1189367077299704627 872682385967987080 (31392043322/2) 594683538649852313 (lowBits 37 (31392043322/2)) (by decide +kernel) (by decide +kernel)
    have check_137483 : ∃ v : ZMod 1189367077299704627, ((872682385967987080 : ZMod 1189367077299704627)^(31392043322/137483)-1)*v=1 :=
      unit_check 1189367077299704627 872682385967987080 (31392043322/137483) 969495957583229709 (lowBits 37 (31392043322/137483)) (by decide +kernel) (by decide +kernel)
    have check_114167 : ∃ v : ZMod 1189367077299704627, ((872682385967987080 : ZMod 1189367077299704627)^(31392043322/114167)-1)*v=1 :=
      unit_check 1189367077299704627 872682385967987080 (31392043322/114167) 228572522033707672 (lowBits 37 (31392043322/114167)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_137483
    · exact check_114167

#print axioms prime_1189367077299704627
end A154258.OptimalPrimeGraph
