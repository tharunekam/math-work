import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder010
import OptimalOrder111
import OptimalOrder084
import OptimalOrder096
import OptimalOrder323

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_342991174776559 : Nat.Prime 342991174776559 := by
  apply prime_from_factor_list (F:=7034706294) (w:=96521508049905) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,7,11,47,47,61,113] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_47
    · exact prime_47
    · exact prime_61
    · exact prime_113
  · exact power_one (lowBits 35 7034706294) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 342991174776559, ((96521508049905 : ZMod 342991174776559)^(7034706294/2)-1)*v=1 :=
      unit_check 342991174776559 96521508049905 (7034706294/2) 171495587388279 (lowBits 35 (7034706294/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 342991174776559, ((96521508049905 : ZMod 342991174776559)^(7034706294/3)-1)*v=1 :=
      unit_check 342991174776559 96521508049905 (7034706294/3) 39848584751468 (lowBits 35 (7034706294/3)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 342991174776559, ((96521508049905 : ZMod 342991174776559)^(7034706294/7)-1)*v=1 :=
      unit_check 342991174776559 96521508049905 (7034706294/7) 254725900105208 (lowBits 35 (7034706294/7)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 342991174776559, ((96521508049905 : ZMod 342991174776559)^(7034706294/11)-1)*v=1 :=
      unit_check 342991174776559 96521508049905 (7034706294/11) 284644447754565 (lowBits 35 (7034706294/11)) (by decide +kernel) (by decide +kernel)
    have check_47 : ∃ v : ZMod 342991174776559, ((96521508049905 : ZMod 342991174776559)^(7034706294/47)-1)*v=1 :=
      unit_check 342991174776559 96521508049905 (7034706294/47) 85796782369337 (lowBits 35 (7034706294/47)) (by decide +kernel) (by decide +kernel)
    have check_61 : ∃ v : ZMod 342991174776559, ((96521508049905 : ZMod 342991174776559)^(7034706294/61)-1)*v=1 :=
      unit_check 342991174776559 96521508049905 (7034706294/61) 226566791714758 (lowBits 35 (7034706294/61)) (by decide +kernel) (by decide +kernel)
    have check_113 : ∃ v : ZMod 342991174776559, ((96521508049905 : ZMod 342991174776559)^(7034706294/113)-1)*v=1 :=
      unit_check 342991174776559 96521508049905 (7034706294/113) 85949540935176 (lowBits 35 (7034706294/113)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_7
    · exact check_11
    · exact check_47
    · exact check_47
    · exact check_61
    · exact check_113

#print axioms prime_342991174776559
end A154258.OptimalPrimeGraph
