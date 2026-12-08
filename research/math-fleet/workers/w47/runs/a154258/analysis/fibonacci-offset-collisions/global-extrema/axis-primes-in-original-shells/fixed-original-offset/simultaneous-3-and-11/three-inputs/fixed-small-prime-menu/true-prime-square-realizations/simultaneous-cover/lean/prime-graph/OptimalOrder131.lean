import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder111
import OptimalOrder020
import OptimalOrder130

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_3440046529479568212733 : Nat.Prime 3440046529479568212733 := by
  apply prime_from_factor_list (F:=234483125316) (w:=3081388219046007340724) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,11,23,77234231] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_23
    · exact prime_77234231
  · exact power_one (lowBits 40 234483125316) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 3440046529479568212733, ((3081388219046007340724 : ZMod 3440046529479568212733)^(234483125316/2)-1)*v=1 :=
      unit_check 3440046529479568212733 3081388219046007340724 (234483125316/2) 1720023264739784106366 (lowBits 40 (234483125316/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 3440046529479568212733, ((3081388219046007340724 : ZMod 3440046529479568212733)^(234483125316/3)-1)*v=1 :=
      unit_check 3440046529479568212733 3081388219046007340724 (234483125316/3) 2806062263731275687779 (lowBits 40 (234483125316/3)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 3440046529479568212733, ((3081388219046007340724 : ZMod 3440046529479568212733)^(234483125316/11)-1)*v=1 :=
      unit_check 3440046529479568212733 3081388219046007340724 (234483125316/11) 184335393284365849974 (lowBits 40 (234483125316/11)) (by decide +kernel) (by decide +kernel)
    have check_23 : ∃ v : ZMod 3440046529479568212733, ((3081388219046007340724 : ZMod 3440046529479568212733)^(234483125316/23)-1)*v=1 :=
      unit_check 3440046529479568212733 3081388219046007340724 (234483125316/23) 2325496115337121138139 (lowBits 40 (234483125316/23)) (by decide +kernel) (by decide +kernel)
    have check_77234231 : ∃ v : ZMod 3440046529479568212733, ((3081388219046007340724 : ZMod 3440046529479568212733)^(234483125316/77234231)-1)*v=1 :=
      unit_check 3440046529479568212733 3081388219046007340724 (234483125316/77234231) 56814106005167722662 (lowBits 40 (234483125316/77234231)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_11
    · exact check_23
    · exact check_77234231

#print axioms prime_3440046529479568212733
end A154258.OptimalPrimeGraph
