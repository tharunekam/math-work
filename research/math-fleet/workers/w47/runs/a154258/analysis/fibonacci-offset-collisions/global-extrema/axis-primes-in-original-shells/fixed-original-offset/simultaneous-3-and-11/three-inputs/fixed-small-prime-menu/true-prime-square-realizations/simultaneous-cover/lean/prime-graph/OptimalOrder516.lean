import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder009
import OptimalOrder512
import OptimalOrder515

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1419264466124871721 : Nat.Prime 1419264466124871721 := by
  apply prime_from_factor_list (F:=1419264466124871720) (w:=29) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,3,5,19,463501,1343005549] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_463501
    · exact prime_1343005549
  · exact power_one (lowBits 63 1419264466124871720) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1419264466124871721, ((29 : ZMod 1419264466124871721)^(1419264466124871720/2)-1)*v=1 :=
      unit_check 1419264466124871721 29 (1419264466124871720/2) 709632233062435860 (lowBits 63 (1419264466124871720/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1419264466124871721, ((29 : ZMod 1419264466124871721)^(1419264466124871720/3)-1)*v=1 :=
      unit_check 1419264466124871721 29 (1419264466124871720/3) 983280956067805994 (lowBits 63 (1419264466124871720/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 1419264466124871721, ((29 : ZMod 1419264466124871721)^(1419264466124871720/5)-1)*v=1 :=
      unit_check 1419264466124871721 29 (1419264466124871720/5) 40602481477576298 (lowBits 63 (1419264466124871720/5)) (by decide +kernel) (by decide +kernel)
    have check_19 : ∃ v : ZMod 1419264466124871721, ((29 : ZMod 1419264466124871721)^(1419264466124871720/19)-1)*v=1 :=
      unit_check 1419264466124871721 29 (1419264466124871720/19) 675730426039269859 (lowBits 63 (1419264466124871720/19)) (by decide +kernel) (by decide +kernel)
    have check_463501 : ∃ v : ZMod 1419264466124871721, ((29 : ZMod 1419264466124871721)^(1419264466124871720/463501)-1)*v=1 :=
      unit_check 1419264466124871721 29 (1419264466124871720/463501) 1039008512004762325 (lowBits 63 (1419264466124871720/463501)) (by decide +kernel) (by decide +kernel)
    have check_1343005549 : ∃ v : ZMod 1419264466124871721, ((29 : ZMod 1419264466124871721)^(1419264466124871720/1343005549)-1)*v=1 :=
      unit_check 1419264466124871721 29 (1419264466124871720/1343005549) 1184185606269375381 (lowBits 63 (1419264466124871720/1343005549)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_19
    · exact check_463501
    · exact check_1343005549

#print axioms prime_1419264466124871721
end A154258.OptimalPrimeGraph
