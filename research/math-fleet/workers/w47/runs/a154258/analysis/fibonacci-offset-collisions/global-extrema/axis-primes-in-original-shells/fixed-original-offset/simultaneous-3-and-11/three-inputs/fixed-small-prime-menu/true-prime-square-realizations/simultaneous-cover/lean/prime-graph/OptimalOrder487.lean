import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder485
import OptimalOrder486

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_2497477891 : Nat.Prime 2497477891 := by
  apply prime_from_factor_list (F:=2497477890) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,5,383,217361] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_383
    · exact prime_217361
  · exact power_one (lowBits 34 2497477890) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 2497477891, ((2 : ZMod 2497477891)^(2497477890/2)-1)*v=1 :=
      unit_check 2497477891 2 (2497477890/2) 1248738945 (lowBits 34 (2497477890/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 2497477891, ((2 : ZMod 2497477891)^(2497477890/3)-1)*v=1 :=
      unit_check 2497477891 2 (2497477890/3) 2131669245 (lowBits 34 (2497477890/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 2497477891, ((2 : ZMod 2497477891)^(2497477890/5)-1)*v=1 :=
      unit_check 2497477891 2 (2497477890/5) 313024444 (lowBits 34 (2497477890/5)) (by decide +kernel) (by decide +kernel)
    have check_383 : ∃ v : ZMod 2497477891, ((2 : ZMod 2497477891)^(2497477890/383)-1)*v=1 :=
      unit_check 2497477891 2 (2497477890/383) 1338404400 (lowBits 34 (2497477890/383)) (by decide +kernel) (by decide +kernel)
    have check_217361 : ∃ v : ZMod 2497477891, ((2 : ZMod 2497477891)^(2497477890/217361)-1)*v=1 :=
      unit_check 2497477891 2 (2497477890/217361) 472538044 (lowBits 34 (2497477890/217361)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_383
    · exact check_217361

#print axioms prime_2497477891
end A154258.OptimalPrimeGraph
