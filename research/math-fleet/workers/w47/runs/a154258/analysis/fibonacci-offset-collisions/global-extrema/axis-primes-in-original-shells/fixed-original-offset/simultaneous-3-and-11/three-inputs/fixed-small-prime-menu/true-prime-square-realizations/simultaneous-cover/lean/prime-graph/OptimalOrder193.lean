import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder191
import OptimalOrder192

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_493223911 : Nat.Prime 493223911 := by
  apply prime_from_factor_list (F:=493223910) (w:=11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,5,109,150833] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_109
    · exact prime_150833
  · exact power_one (lowBits 31 493223910) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 493223911, ((11 : ZMod 493223911)^(493223910/2)-1)*v=1 :=
      unit_check 493223911 11 (493223910/2) 246611955 (lowBits 31 (493223910/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 493223911, ((11 : ZMod 493223911)^(493223910/3)-1)*v=1 :=
      unit_check 493223911 11 (493223910/3) 350428540 (lowBits 31 (493223910/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 493223911, ((11 : ZMod 493223911)^(493223910/5)-1)*v=1 :=
      unit_check 493223911 11 (493223910/5) 242901609 (lowBits 31 (493223910/5)) (by decide +kernel) (by decide +kernel)
    have check_109 : ∃ v : ZMod 493223911, ((11 : ZMod 493223911)^(493223910/109)-1)*v=1 :=
      unit_check 493223911 11 (493223910/109) 24264909 (lowBits 31 (493223910/109)) (by decide +kernel) (by decide +kernel)
    have check_150833 : ∃ v : ZMod 493223911, ((11 : ZMod 493223911)^(493223910/150833)-1)*v=1 :=
      unit_check 493223911 11 (493223910/150833) 37500399 (lowBits 31 (493223910/150833)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_109
    · exact check_150833

#print axioms prime_493223911
end A154258.OptimalPrimeGraph
