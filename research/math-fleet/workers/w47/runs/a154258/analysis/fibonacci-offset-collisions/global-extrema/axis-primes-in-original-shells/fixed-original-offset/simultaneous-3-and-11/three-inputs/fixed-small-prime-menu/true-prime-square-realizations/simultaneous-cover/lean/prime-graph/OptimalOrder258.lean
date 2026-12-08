import ElementaryOrder
import OptimalOrder001
import OptimalOrder257

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_17834393757809 : Nat.Prime 17834393757809 := by
  apply prime_from_factor_list (F:=17834393757808) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,1114649609863] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1114649609863
  · exact power_one (lowBits 47 17834393757808) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 17834393757809, ((3 : ZMod 17834393757809)^(17834393757808/2)-1)*v=1 :=
      unit_check 17834393757809 3 (17834393757808/2) 8917196878904 (lowBits 47 (17834393757808/2)) (by decide +kernel) (by decide +kernel)
    have check_1114649609863 : ∃ v : ZMod 17834393757809, ((3 : ZMod 17834393757809)^(17834393757808/1114649609863)-1)*v=1 :=
      unit_check 17834393757809 3 (17834393757808/1114649609863) 3988095426989 (lowBits 47 (17834393757808/1114649609863)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_1114649609863

#print axioms prime_17834393757809
end A154258.OptimalPrimeGraph
