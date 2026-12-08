import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder111
import OptimalOrder152
import OptimalOrder153
import OptimalOrder154
import OptimalOrder155

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_3418073026745155930631833 : Nat.Prime 3418073026745155930631833 := by
  apply prime_from_factor_list (F:=370323892284456) (w:=647228087646121635462060) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,3,11,31,599,619,122039] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_31
    · exact prime_599
    · exact prime_619
    · exact prime_122039
  · exact power_one (lowBits 51 370323892284456) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 3418073026745155930631833, ((647228087646121635462060 : ZMod 3418073026745155930631833)^(370323892284456/2)-1)*v=1 :=
      unit_check 3418073026745155930631833 647228087646121635462060 (370323892284456/2) 1709036513372577965315916 (lowBits 51 (370323892284456/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 3418073026745155930631833, ((647228087646121635462060 : ZMod 3418073026745155930631833)^(370323892284456/3)-1)*v=1 :=
      unit_check 3418073026745155930631833 647228087646121635462060 (370323892284456/3) 509709801647264421356801 (lowBits 51 (370323892284456/3)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 3418073026745155930631833, ((647228087646121635462060 : ZMod 3418073026745155930631833)^(370323892284456/11)-1)*v=1 :=
      unit_check 3418073026745155930631833 647228087646121635462060 (370323892284456/11) 1069346808591663050952776 (lowBits 51 (370323892284456/11)) (by decide +kernel) (by decide +kernel)
    have check_31 : ∃ v : ZMod 3418073026745155930631833, ((647228087646121635462060 : ZMod 3418073026745155930631833)^(370323892284456/31)-1)*v=1 :=
      unit_check 3418073026745155930631833 647228087646121635462060 (370323892284456/31) 2495773366564712546540950 (lowBits 51 (370323892284456/31)) (by decide +kernel) (by decide +kernel)
    have check_599 : ∃ v : ZMod 3418073026745155930631833, ((647228087646121635462060 : ZMod 3418073026745155930631833)^(370323892284456/599)-1)*v=1 :=
      unit_check 3418073026745155930631833 647228087646121635462060 (370323892284456/599) 2216149089966871653483257 (lowBits 51 (370323892284456/599)) (by decide +kernel) (by decide +kernel)
    have check_619 : ∃ v : ZMod 3418073026745155930631833, ((647228087646121635462060 : ZMod 3418073026745155930631833)^(370323892284456/619)-1)*v=1 :=
      unit_check 3418073026745155930631833 647228087646121635462060 (370323892284456/619) 2678450109383066334671283 (lowBits 51 (370323892284456/619)) (by decide +kernel) (by decide +kernel)
    have check_122039 : ∃ v : ZMod 3418073026745155930631833, ((647228087646121635462060 : ZMod 3418073026745155930631833)^(370323892284456/122039)-1)*v=1 :=
      unit_check 3418073026745155930631833 647228087646121635462060 (370323892284456/122039) 2515334927342486468617077 (lowBits 51 (370323892284456/122039)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_11
    · exact check_31
    · exact check_599
    · exact check_619
    · exact check_122039

#print axioms prime_3418073026745155930631833
end A154258.OptimalPrimeGraph
