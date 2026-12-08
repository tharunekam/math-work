import ElementaryOrder
import OptimalOrder001
import OptimalOrder291
import OptimalOrder439
import OptimalOrder441

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_18569703410096869607 : Nat.Prime 18569703410096869607 := by
  apply prime_from_factor_list (F:=18569703410096869606) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,71,40009,3268578550477] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_71
    · exact prime_40009
    · exact prime_3268578550477
  · exact power_one (lowBits 67 18569703410096869606) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 18569703410096869607, ((5 : ZMod 18569703410096869607)^(18569703410096869606/2)-1)*v=1 :=
      unit_check 18569703410096869607 5 (18569703410096869606/2) 9284851705048434803 (lowBits 67 (18569703410096869606/2)) (by decide +kernel) (by decide +kernel)
    have check_71 : ∃ v : ZMod 18569703410096869607, ((5 : ZMod 18569703410096869607)^(18569703410096869606/71)-1)*v=1 :=
      unit_check 18569703410096869607 5 (18569703410096869606/71) 15486887611862712826 (lowBits 67 (18569703410096869606/71)) (by decide +kernel) (by decide +kernel)
    have check_40009 : ∃ v : ZMod 18569703410096869607, ((5 : ZMod 18569703410096869607)^(18569703410096869606/40009)-1)*v=1 :=
      unit_check 18569703410096869607 5 (18569703410096869606/40009) 9419490361128494248 (lowBits 67 (18569703410096869606/40009)) (by decide +kernel) (by decide +kernel)
    have check_3268578550477 : ∃ v : ZMod 18569703410096869607, ((5 : ZMod 18569703410096869607)^(18569703410096869606/3268578550477)-1)*v=1 :=
      unit_check 18569703410096869607 5 (18569703410096869606/3268578550477) 1512185238027460300 (lowBits 67 (18569703410096869606/3268578550477)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_71
    · exact check_40009
    · exact check_3268578550477

#print axioms prime_18569703410096869607
end A154258.OptimalPrimeGraph
