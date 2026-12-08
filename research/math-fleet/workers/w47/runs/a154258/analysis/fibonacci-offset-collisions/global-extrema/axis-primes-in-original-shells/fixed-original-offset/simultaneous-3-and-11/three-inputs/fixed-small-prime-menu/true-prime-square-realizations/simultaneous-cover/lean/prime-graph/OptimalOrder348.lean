import ElementaryOrder
import OptimalOrder001
import OptimalOrder021
import OptimalOrder189
import OptimalOrder345
import OptimalOrder347

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_20624416928580517180313 : Nat.Prime 20624416928580517180313 := by
  apply prime_from_factor_list (F:=20624416928580517180312) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,59,163,3181,84272990855407] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_59
    · exact prime_163
    · exact prime_3181
    · exact prime_84272990855407
  · exact power_one (lowBits 77 20624416928580517180312) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 20624416928580517180313, ((3 : ZMod 20624416928580517180313)^(20624416928580517180312/2)-1)*v=1 :=
      unit_check 20624416928580517180313 3 (20624416928580517180312/2) 10312208464290258590156 (lowBits 77 (20624416928580517180312/2)) (by decide +kernel) (by decide +kernel)
    have check_59 : ∃ v : ZMod 20624416928580517180313, ((3 : ZMod 20624416928580517180313)^(20624416928580517180312/59)-1)*v=1 :=
      unit_check 20624416928580517180313 3 (20624416928580517180312/59) 6736860751262277446694 (lowBits 77 (20624416928580517180312/59)) (by decide +kernel) (by decide +kernel)
    have check_163 : ∃ v : ZMod 20624416928580517180313, ((3 : ZMod 20624416928580517180313)^(20624416928580517180312/163)-1)*v=1 :=
      unit_check 20624416928580517180313 3 (20624416928580517180312/163) 17686690325583552214325 (lowBits 77 (20624416928580517180312/163)) (by decide +kernel) (by decide +kernel)
    have check_3181 : ∃ v : ZMod 20624416928580517180313, ((3 : ZMod 20624416928580517180313)^(20624416928580517180312/3181)-1)*v=1 :=
      unit_check 20624416928580517180313 3 (20624416928580517180312/3181) 5873017303239539662701 (lowBits 77 (20624416928580517180312/3181)) (by decide +kernel) (by decide +kernel)
    have check_84272990855407 : ∃ v : ZMod 20624416928580517180313, ((3 : ZMod 20624416928580517180313)^(20624416928580517180312/84272990855407)-1)*v=1 :=
      unit_check 20624416928580517180313 3 (20624416928580517180312/84272990855407) 12523440858242272441701 (lowBits 77 (20624416928580517180312/84272990855407)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_59
    · exact check_163
    · exact check_3181
    · exact check_84272990855407

#print axioms prime_20624416928580517180313
end A154258.OptimalPrimeGraph
