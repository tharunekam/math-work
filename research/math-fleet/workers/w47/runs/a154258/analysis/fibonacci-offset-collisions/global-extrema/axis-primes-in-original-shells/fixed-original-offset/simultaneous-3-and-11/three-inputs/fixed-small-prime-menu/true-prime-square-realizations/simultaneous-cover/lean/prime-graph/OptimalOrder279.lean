import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder225
import OptimalOrder278

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_969236131 : Nat.Prime 969236131 := by
  apply prime_from_factor_list (F:=969236130) (w:=10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,5,17,1900463] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_1900463
  · exact power_one (lowBits 32 969236130) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 969236131, ((10 : ZMod 969236131)^(969236130/2)-1)*v=1 :=
      unit_check 969236131 10 (969236130/2) 484618065 (lowBits 32 (969236130/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 969236131, ((10 : ZMod 969236131)^(969236130/3)-1)*v=1 :=
      unit_check 969236131 10 (969236130/3) 174725859 (lowBits 32 (969236130/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 969236131, ((10 : ZMod 969236131)^(969236130/5)-1)*v=1 :=
      unit_check 969236131 10 (969236130/5) 517929458 (lowBits 32 (969236130/5)) (by decide +kernel) (by decide +kernel)
    have check_17 : ∃ v : ZMod 969236131, ((10 : ZMod 969236131)^(969236130/17)-1)*v=1 :=
      unit_check 969236131 10 (969236130/17) 148169879 (lowBits 32 (969236130/17)) (by decide +kernel) (by decide +kernel)
    have check_1900463 : ∃ v : ZMod 969236131, ((10 : ZMod 969236131)^(969236130/1900463)-1)*v=1 :=
      unit_check 969236131 10 (969236130/1900463) 731477721 (lowBits 32 (969236130/1900463)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_17
    · exact check_1900463

#print axioms prime_969236131
end A154258.OptimalPrimeGraph
