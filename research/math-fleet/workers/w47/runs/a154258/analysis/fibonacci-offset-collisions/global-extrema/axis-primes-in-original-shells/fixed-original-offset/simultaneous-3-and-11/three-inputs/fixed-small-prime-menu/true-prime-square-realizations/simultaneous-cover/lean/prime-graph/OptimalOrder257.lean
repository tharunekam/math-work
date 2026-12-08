import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder084
import OptimalOrder256

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1114649609863 : Nat.Prime 1114649609863 := by
  apply prime_from_factor_list (F:=1114649609862) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,47,3952658191] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_3952658191
  · exact power_one (lowBits 43 1114649609862) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1114649609863, ((3 : ZMod 1114649609863)^(1114649609862/2)-1)*v=1 :=
      unit_check 1114649609863 3 (1114649609862/2) 557324804931 (lowBits 43 (1114649609862/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1114649609863, ((3 : ZMod 1114649609863)^(1114649609862/3)-1)*v=1 :=
      unit_check 1114649609863 3 (1114649609862/3) 944898577151 (lowBits 43 (1114649609862/3)) (by decide +kernel) (by decide +kernel)
    have check_47 : ∃ v : ZMod 1114649609863, ((3 : ZMod 1114649609863)^(1114649609862/47)-1)*v=1 :=
      unit_check 1114649609863 3 (1114649609862/47) 731064321943 (lowBits 43 (1114649609862/47)) (by decide +kernel) (by decide +kernel)
    have check_3952658191 : ∃ v : ZMod 1114649609863, ((3 : ZMod 1114649609863)^(1114649609862/3952658191)-1)*v=1 :=
      unit_check 1114649609863 3 (1114649609862/3952658191) 200155509490 (lowBits 43 (1114649609862/3952658191)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_47
    · exact check_3952658191

#print axioms prime_1114649609863
end A154258.OptimalPrimeGraph
