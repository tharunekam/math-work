import ElementaryOrder
import OptimalOrder001
import OptimalOrder111
import OptimalOrder006
import OptimalOrder112
import OptimalOrder061

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1584860267 : Nat.Prime 1584860267 := by
  apply prime_from_factor_list (F:=1584860266) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,11,29,83,173,173] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_11
    · exact prime_29
    · exact prime_83
    · exact prime_173
    · exact prime_173
  · exact power_one (lowBits 33 1584860266) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1584860267, ((2 : ZMod 1584860267)^(1584860266/2)-1)*v=1 :=
      unit_check 1584860267 2 (1584860266/2) 792430133 (lowBits 33 (1584860266/2)) (by decide +kernel) (by decide +kernel)
    have check_11 : ∃ v : ZMod 1584860267, ((2 : ZMod 1584860267)^(1584860266/11)-1)*v=1 :=
      unit_check 1584860267 2 (1584860266/11) 1509400914 (lowBits 33 (1584860266/11)) (by decide +kernel) (by decide +kernel)
    have check_29 : ∃ v : ZMod 1584860267, ((2 : ZMod 1584860267)^(1584860266/29)-1)*v=1 :=
      unit_check 1584860267 2 (1584860266/29) 904727625 (lowBits 33 (1584860266/29)) (by decide +kernel) (by decide +kernel)
    have check_83 : ∃ v : ZMod 1584860267, ((2 : ZMod 1584860267)^(1584860266/83)-1)*v=1 :=
      unit_check 1584860267 2 (1584860266/83) 1484197962 (lowBits 33 (1584860266/83)) (by decide +kernel) (by decide +kernel)
    have check_173 : ∃ v : ZMod 1584860267, ((2 : ZMod 1584860267)^(1584860266/173)-1)*v=1 :=
      unit_check 1584860267 2 (1584860266/173) 134072240 (lowBits 33 (1584860266/173)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_11
    · exact check_29
    · exact check_83
    · exact check_173
    · exact check_173

#print axioms prime_1584860267
end A154258.OptimalPrimeGraph
