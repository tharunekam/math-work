import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder377
import OptimalOrder380

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_29495303460829489 : Nat.Prime 29495303460829489 := by
  apply prime_from_factor_list (F:=29495303460829488) (w:=11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,3,30269,20300818949] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_30269
    · exact prime_20300818949
  · exact power_one (lowBits 57 29495303460829488) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 29495303460829489, ((11 : ZMod 29495303460829489)^(29495303460829488/2)-1)*v=1 :=
      unit_check 29495303460829489 11 (29495303460829488/2) 14747651730414744 (lowBits 57 (29495303460829488/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 29495303460829489, ((11 : ZMod 29495303460829489)^(29495303460829488/3)-1)*v=1 :=
      unit_check 29495303460829489 11 (29495303460829488/3) 13420206207369328 (lowBits 57 (29495303460829488/3)) (by decide +kernel) (by decide +kernel)
    have check_30269 : ∃ v : ZMod 29495303460829489, ((11 : ZMod 29495303460829489)^(29495303460829488/30269)-1)*v=1 :=
      unit_check 29495303460829489 11 (29495303460829488/30269) 21878583273647963 (lowBits 57 (29495303460829488/30269)) (by decide +kernel) (by decide +kernel)
    have check_20300818949 : ∃ v : ZMod 29495303460829489, ((11 : ZMod 29495303460829489)^(29495303460829488/20300818949)-1)*v=1 :=
      unit_check 29495303460829489 11 (29495303460829488/20300818949) 25978992386737758 (lowBits 57 (29495303460829488/20300818949)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_30269
    · exact check_20300818949

#print axioms prime_29495303460829489
end A154258.OptimalPrimeGraph
