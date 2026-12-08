import ElementaryOrder
import OptimalOrder001
import OptimalOrder423
import OptimalOrder424

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_219240598289 : Nat.Prime 219240598289 := by
  apply prime_from_factor_list (F:=219240598288) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,3119,4393247] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3119
    · exact prime_4393247
  · exact power_one (lowBits 40 219240598288) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 219240598289, ((3 : ZMod 219240598289)^(219240598288/2)-1)*v=1 :=
      unit_check 219240598289 3 (219240598288/2) 109620299144 (lowBits 40 (219240598288/2)) (by decide +kernel) (by decide +kernel)
    have check_3119 : ∃ v : ZMod 219240598289, ((3 : ZMod 219240598289)^(219240598288/3119)-1)*v=1 :=
      unit_check 219240598289 3 (219240598288/3119) 21732832415 (lowBits 40 (219240598288/3119)) (by decide +kernel) (by decide +kernel)
    have check_4393247 : ∃ v : ZMod 219240598289, ((3 : ZMod 219240598289)^(219240598288/4393247)-1)*v=1 :=
      unit_check 219240598289 3 (219240598288/4393247) 128281724494 (lowBits 40 (219240598288/4393247)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3119
    · exact check_4393247

#print axioms prime_219240598289
end A154258.OptimalPrimeGraph
