import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder009
import OptimalOrder312

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_653225024741 : Nat.Prime 653225024741 := by
  apply prime_from_factor_list (F:=653225024740) (w:=10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,5,19,1719013223] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_1719013223
  · exact power_one (lowBits 42 653225024740) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 653225024741, ((10 : ZMod 653225024741)^(653225024740/2)-1)*v=1 :=
      unit_check 653225024741 10 (653225024740/2) 326612512370 (lowBits 42 (653225024740/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 653225024741, ((10 : ZMod 653225024741)^(653225024740/5)-1)*v=1 :=
      unit_check 653225024741 10 (653225024740/5) 479659071119 (lowBits 42 (653225024740/5)) (by decide +kernel) (by decide +kernel)
    have check_19 : ∃ v : ZMod 653225024741, ((10 : ZMod 653225024741)^(653225024740/19)-1)*v=1 :=
      unit_check 653225024741 10 (653225024740/19) 355815023661 (lowBits 42 (653225024740/19)) (by decide +kernel) (by decide +kernel)
    have check_1719013223 : ∃ v : ZMod 653225024741, ((10 : ZMod 653225024741)^(653225024740/1719013223)-1)*v=1 :=
      unit_check 653225024741 10 (653225024740/1719013223) 255990459138 (lowBits 42 (653225024740/1719013223)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_5
    · exact check_19
    · exact check_1719013223

#print axioms prime_653225024741
end A154258.OptimalPrimeGraph
