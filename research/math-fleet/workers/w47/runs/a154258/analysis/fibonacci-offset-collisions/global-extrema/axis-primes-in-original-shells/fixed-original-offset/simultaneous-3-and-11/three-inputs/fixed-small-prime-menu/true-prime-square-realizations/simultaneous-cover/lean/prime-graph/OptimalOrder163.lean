import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder162

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_4676968328872571 : Nat.Prime 4676968328872571 := by
  apply prime_from_factor_list (F:=401080870) (w:=3318256280789452) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,5,40108087] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_5
    · exact prime_40108087
  · exact power_one (lowBits 31 401080870) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 4676968328872571, ((3318256280789452 : ZMod 4676968328872571)^(401080870/2)-1)*v=1 :=
      unit_check 4676968328872571 3318256280789452 (401080870/2) 2338484164436285 (lowBits 31 (401080870/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 4676968328872571, ((3318256280789452 : ZMod 4676968328872571)^(401080870/5)-1)*v=1 :=
      unit_check 4676968328872571 3318256280789452 (401080870/5) 430989544946255 (lowBits 31 (401080870/5)) (by decide +kernel) (by decide +kernel)
    have check_40108087 : ∃ v : ZMod 4676968328872571, ((3318256280789452 : ZMod 4676968328872571)^(401080870/40108087)-1)*v=1 :=
      unit_check 4676968328872571 3318256280789452 (401080870/40108087) 1058022119291133 (lowBits 31 (401080870/40108087)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_5
    · exact check_40108087

#print axioms prime_4676968328872571
end A154258.OptimalPrimeGraph
