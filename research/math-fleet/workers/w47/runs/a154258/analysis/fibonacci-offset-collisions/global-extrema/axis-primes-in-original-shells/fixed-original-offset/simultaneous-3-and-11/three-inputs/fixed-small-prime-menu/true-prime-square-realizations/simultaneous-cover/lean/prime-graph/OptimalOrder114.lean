import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder113

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_112397865446973693079 : Nat.Prime 112397865446973693079 := by
  apply prime_from_factor_list (F:=85582454418) (w:=100224094271220120330) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,3,3,1584860267] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_1584860267
  · exact power_one (lowBits 39 85582454418) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 112397865446973693079, ((100224094271220120330 : ZMod 112397865446973693079)^(85582454418/2)-1)*v=1 :=
      unit_check 112397865446973693079 100224094271220120330 (85582454418/2) 56198932723486846539 (lowBits 39 (85582454418/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 112397865446973693079, ((100224094271220120330 : ZMod 112397865446973693079)^(85582454418/3)-1)*v=1 :=
      unit_check 112397865446973693079 100224094271220120330 (85582454418/3) 91002009043019559000 (lowBits 39 (85582454418/3)) (by decide +kernel) (by decide +kernel)
    have check_1584860267 : ∃ v : ZMod 112397865446973693079, ((100224094271220120330 : ZMod 112397865446973693079)^(85582454418/1584860267)-1)*v=1 :=
      unit_check 112397865446973693079 100224094271220120330 (85582454418/1584860267) 81956220044634041159 (lowBits 39 (85582454418/1584860267)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_3
    · exact check_1584860267

#print axioms prime_112397865446973693079
end A154258.OptimalPrimeGraph
