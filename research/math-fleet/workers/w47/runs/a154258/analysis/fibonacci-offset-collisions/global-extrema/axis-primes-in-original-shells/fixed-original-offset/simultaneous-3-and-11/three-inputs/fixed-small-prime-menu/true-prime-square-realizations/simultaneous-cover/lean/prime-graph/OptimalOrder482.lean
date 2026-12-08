import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder203
import OptimalOrder479
import OptimalOrder480
import OptimalOrder481

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_406668911341728559981 : Nat.Prime 406668911341728559981 := by
  apply prime_from_factor_list (F:=125814215507340) (w:=40192301724991971745) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,5,53,139,6599,43133] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_53
    · exact prime_139
    · exact prime_6599
    · exact prime_43133
  · exact power_one (lowBits 49 125814215507340) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 406668911341728559981, ((40192301724991971745 : ZMod 406668911341728559981)^(125814215507340/2)-1)*v=1 :=
      unit_check 406668911341728559981 40192301724991971745 (125814215507340/2) 203334455670864279990 (lowBits 49 (125814215507340/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 406668911341728559981, ((40192301724991971745 : ZMod 406668911341728559981)^(125814215507340/3)-1)*v=1 :=
      unit_check 406668911341728559981 40192301724991971745 (125814215507340/3) 341623160286892799692 (lowBits 49 (125814215507340/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 406668911341728559981, ((40192301724991971745 : ZMod 406668911341728559981)^(125814215507340/5)-1)*v=1 :=
      unit_check 406668911341728559981 40192301724991971745 (125814215507340/5) 259617913133249049491 (lowBits 49 (125814215507340/5)) (by decide +kernel) (by decide +kernel)
    have check_53 : ∃ v : ZMod 406668911341728559981, ((40192301724991971745 : ZMod 406668911341728559981)^(125814215507340/53)-1)*v=1 :=
      unit_check 406668911341728559981 40192301724991971745 (125814215507340/53) 402761519753368435993 (lowBits 49 (125814215507340/53)) (by decide +kernel) (by decide +kernel)
    have check_139 : ∃ v : ZMod 406668911341728559981, ((40192301724991971745 : ZMod 406668911341728559981)^(125814215507340/139)-1)*v=1 :=
      unit_check 406668911341728559981 40192301724991971745 (125814215507340/139) 261756748363742334302 (lowBits 49 (125814215507340/139)) (by decide +kernel) (by decide +kernel)
    have check_6599 : ∃ v : ZMod 406668911341728559981, ((40192301724991971745 : ZMod 406668911341728559981)^(125814215507340/6599)-1)*v=1 :=
      unit_check 406668911341728559981 40192301724991971745 (125814215507340/6599) 49687748378832005951 (lowBits 49 (125814215507340/6599)) (by decide +kernel) (by decide +kernel)
    have check_43133 : ∃ v : ZMod 406668911341728559981, ((40192301724991971745 : ZMod 406668911341728559981)^(125814215507340/43133)-1)*v=1 :=
      unit_check 406668911341728559981 40192301724991971745 (125814215507340/43133) 195327414760806284124 (lowBits 49 (125814215507340/43133)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_53
    · exact check_139
    · exact check_6599
    · exact check_43133

#print axioms prime_406668911341728559981
end A154258.OptimalPrimeGraph
