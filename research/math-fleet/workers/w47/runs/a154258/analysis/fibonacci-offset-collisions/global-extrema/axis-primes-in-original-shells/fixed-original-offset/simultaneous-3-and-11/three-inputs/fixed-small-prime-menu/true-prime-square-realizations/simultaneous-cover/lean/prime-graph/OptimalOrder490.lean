import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder488
import OptimalOrder489

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_64753883981728897 : Nat.Prime 64753883981728897 := by
  apply prime_from_factor_list (F:=2087712384) (w:=2616912566768111) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,2,3,1481,3671] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1481
    · exact prime_3671
  · exact power_one (lowBits 33 2087712384) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 64753883981728897, ((2616912566768111 : ZMod 64753883981728897)^(2087712384/2)-1)*v=1 :=
      unit_check 64753883981728897 2616912566768111 (2087712384/2) 32376941990864448 (lowBits 33 (2087712384/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 64753883981728897, ((2616912566768111 : ZMod 64753883981728897)^(2087712384/3)-1)*v=1 :=
      unit_check 64753883981728897 2616912566768111 (2087712384/3) 11898337553692720 (lowBits 33 (2087712384/3)) (by decide +kernel) (by decide +kernel)
    have check_1481 : ∃ v : ZMod 64753883981728897, ((2616912566768111 : ZMod 64753883981728897)^(2087712384/1481)-1)*v=1 :=
      unit_check 64753883981728897 2616912566768111 (2087712384/1481) 18232260402031714 (lowBits 33 (2087712384/1481)) (by decide +kernel) (by decide +kernel)
    have check_3671 : ∃ v : ZMod 64753883981728897, ((2616912566768111 : ZMod 64753883981728897)^(2087712384/3671)-1)*v=1 :=
      unit_check 64753883981728897 2616912566768111 (2087712384/3671) 33962532636214133 (lowBits 33 (2087712384/3671)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_1481
    · exact check_3671

#print axioms prime_64753883981728897
end A154258.OptimalPrimeGraph
