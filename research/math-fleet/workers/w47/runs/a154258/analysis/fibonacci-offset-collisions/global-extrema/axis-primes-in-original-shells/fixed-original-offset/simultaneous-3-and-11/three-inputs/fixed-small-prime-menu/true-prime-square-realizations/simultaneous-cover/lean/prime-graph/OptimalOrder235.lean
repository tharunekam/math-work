import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder229
import OptimalOrder234

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_572580611799632977 : Nat.Prime 572580611799632977 := by
  apply prime_from_factor_list (F:=572580611799632976) (w:=10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,3,547,21807610138621] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_547
    · exact prime_21807610138621
  · exact power_one (lowBits 61 572580611799632976) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 572580611799632977, ((10 : ZMod 572580611799632977)^(572580611799632976/2)-1)*v=1 :=
      unit_check 572580611799632977 10 (572580611799632976/2) 286290305899816488 (lowBits 61 (572580611799632976/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 572580611799632977, ((10 : ZMod 572580611799632977)^(572580611799632976/3)-1)*v=1 :=
      unit_check 572580611799632977 10 (572580611799632976/3) 314050584802323820 (lowBits 61 (572580611799632976/3)) (by decide +kernel) (by decide +kernel)
    have check_547 : ∃ v : ZMod 572580611799632977, ((10 : ZMod 572580611799632977)^(572580611799632976/547)-1)*v=1 :=
      unit_check 572580611799632977 10 (572580611799632976/547) 498116987968552656 (lowBits 61 (572580611799632976/547)) (by decide +kernel) (by decide +kernel)
    have check_21807610138621 : ∃ v : ZMod 572580611799632977, ((10 : ZMod 572580611799632977)^(572580611799632976/21807610138621)-1)*v=1 :=
      unit_check 572580611799632977 10 (572580611799632976/21807610138621) 73953478735368812 (lowBits 61 (572580611799632976/21807610138621)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_547
    · exact check_21807610138621

#print axioms prime_572580611799632977
end A154258.OptimalPrimeGraph
