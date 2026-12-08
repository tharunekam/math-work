import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder225
import OptimalOrder263
import OptimalOrder264
import OptimalOrder267

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1512608553884315947 : Nat.Prime 1512608553884315947 := by
  apply prime_from_factor_list (F:=1512608553884315946) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,17,67,2531,87449923199] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_67
    · exact prime_2531
    · exact prime_87449923199
  · exact power_one (lowBits 63 1512608553884315946) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1512608553884315947, ((2 : ZMod 1512608553884315947)^(1512608553884315946/2)-1)*v=1 :=
      unit_check 1512608553884315947 2 (1512608553884315946/2) 756304276942157973 (lowBits 63 (1512608553884315946/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1512608553884315947, ((2 : ZMod 1512608553884315947)^(1512608553884315946/3)-1)*v=1 :=
      unit_check 1512608553884315947 2 (1512608553884315946/3) 1148903324014623880 (lowBits 63 (1512608553884315946/3)) (by decide +kernel) (by decide +kernel)
    have check_17 : ∃ v : ZMod 1512608553884315947, ((2 : ZMod 1512608553884315947)^(1512608553884315946/17)-1)*v=1 :=
      unit_check 1512608553884315947 2 (1512608553884315946/17) 954636213724847453 (lowBits 63 (1512608553884315946/17)) (by decide +kernel) (by decide +kernel)
    have check_67 : ∃ v : ZMod 1512608553884315947, ((2 : ZMod 1512608553884315947)^(1512608553884315946/67)-1)*v=1 :=
      unit_check 1512608553884315947 2 (1512608553884315946/67) 878159462370063364 (lowBits 63 (1512608553884315946/67)) (by decide +kernel) (by decide +kernel)
    have check_2531 : ∃ v : ZMod 1512608553884315947, ((2 : ZMod 1512608553884315947)^(1512608553884315946/2531)-1)*v=1 :=
      unit_check 1512608553884315947 2 (1512608553884315946/2531) 797723338771870864 (lowBits 63 (1512608553884315946/2531)) (by decide +kernel) (by decide +kernel)
    have check_87449923199 : ∃ v : ZMod 1512608553884315947, ((2 : ZMod 1512608553884315947)^(1512608553884315946/87449923199)-1)*v=1 :=
      unit_check 1512608553884315947 2 (1512608553884315946/87449923199) 197140083332491612 (lowBits 63 (1512608553884315946/87449923199)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_17
    · exact check_67
    · exact check_2531
    · exact check_87449923199

#print axioms prime_1512608553884315947
end A154258.OptimalPrimeGraph
