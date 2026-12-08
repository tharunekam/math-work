import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder009
import OptimalOrder071
import OptimalOrder074

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_40300182096734591 : Nat.Prime 40300182096734591 := by
  apply prime_from_factor_list (F:=40300182096734590) (w:=13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,5,19,219217,967562833] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_219217
    · exact prime_967562833
  · exact power_one (lowBits 58 40300182096734590) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 40300182096734591, ((13 : ZMod 40300182096734591)^(40300182096734590/2)-1)*v=1 :=
      unit_check 40300182096734591 13 (40300182096734590/2) 20150091048367295 (lowBits 58 (40300182096734590/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 40300182096734591, ((13 : ZMod 40300182096734591)^(40300182096734590/5)-1)*v=1 :=
      unit_check 40300182096734591 13 (40300182096734590/5) 36718330303003405 (lowBits 58 (40300182096734590/5)) (by decide +kernel) (by decide +kernel)
    have check_19 : ∃ v : ZMod 40300182096734591, ((13 : ZMod 40300182096734591)^(40300182096734590/19)-1)*v=1 :=
      unit_check 40300182096734591 13 (40300182096734590/19) 4462593291001684 (lowBits 58 (40300182096734590/19)) (by decide +kernel) (by decide +kernel)
    have check_219217 : ∃ v : ZMod 40300182096734591, ((13 : ZMod 40300182096734591)^(40300182096734590/219217)-1)*v=1 :=
      unit_check 40300182096734591 13 (40300182096734590/219217) 25355610712238954 (lowBits 58 (40300182096734590/219217)) (by decide +kernel) (by decide +kernel)
    have check_967562833 : ∃ v : ZMod 40300182096734591, ((13 : ZMod 40300182096734591)^(40300182096734590/967562833)-1)*v=1 :=
      unit_check 40300182096734591 13 (40300182096734590/967562833) 35388793267756590 (lowBits 58 (40300182096734590/967562833)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_5
    · exact check_19
    · exact check_219217
    · exact check_967562833

#print axioms prime_40300182096734591
end A154258.OptimalPrimeGraph
