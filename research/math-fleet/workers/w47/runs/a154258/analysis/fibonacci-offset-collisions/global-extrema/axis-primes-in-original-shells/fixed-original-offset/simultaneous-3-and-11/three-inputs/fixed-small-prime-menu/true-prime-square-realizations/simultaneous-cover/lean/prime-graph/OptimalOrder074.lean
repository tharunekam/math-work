import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder072
import OptimalOrder073

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_967562833 : Nat.Prime 967562833 := by
  apply prime_from_factor_list (F:=967562832) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,3,251,80309] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_251
    · exact prime_80309
  · exact power_one (lowBits 32 967562832) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 967562833, ((5 : ZMod 967562833)^(967562832/2)-1)*v=1 :=
      unit_check 967562833 5 (967562832/2) 483781416 (lowBits 32 (967562832/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 967562833, ((5 : ZMod 967562833)^(967562832/3)-1)*v=1 :=
      unit_check 967562833 5 (967562832/3) 809171375 (lowBits 32 (967562832/3)) (by decide +kernel) (by decide +kernel)
    have check_251 : ∃ v : ZMod 967562833, ((5 : ZMod 967562833)^(967562832/251)-1)*v=1 :=
      unit_check 967562833 5 (967562832/251) 824111352 (lowBits 32 (967562832/251)) (by decide +kernel) (by decide +kernel)
    have check_80309 : ∃ v : ZMod 967562833, ((5 : ZMod 967562833)^(967562832/80309)-1)*v=1 :=
      unit_check 967562833 5 (967562832/80309) 544300758 (lowBits 32 (967562832/80309)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_251
    · exact check_80309

#print axioms prime_967562833
end A154258.OptimalPrimeGraph
