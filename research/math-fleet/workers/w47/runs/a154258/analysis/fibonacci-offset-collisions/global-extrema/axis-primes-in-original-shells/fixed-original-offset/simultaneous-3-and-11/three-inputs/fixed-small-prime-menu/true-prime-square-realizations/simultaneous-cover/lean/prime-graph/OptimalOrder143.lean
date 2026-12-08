import ElementaryOrder
import OptimalOrder001
import OptimalOrder140
import OptimalOrder141
import OptimalOrder142

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_280236943409483 : Nat.Prime 280236943409483 := by
  apply prime_from_factor_list (F:=2239978126) (w:=12432919829763) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,97,2411,4789] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_97
    · exact prime_2411
    · exact prime_4789
  · exact power_one (lowBits 34 2239978126) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 280236943409483, ((12432919829763 : ZMod 280236943409483)^(2239978126/2)-1)*v=1 :=
      unit_check 280236943409483 12432919829763 (2239978126/2) 140118471704741 (lowBits 34 (2239978126/2)) (by decide +kernel) (by decide +kernel)
    have check_97 : ∃ v : ZMod 280236943409483, ((12432919829763 : ZMod 280236943409483)^(2239978126/97)-1)*v=1 :=
      unit_check 280236943409483 12432919829763 (2239978126/97) 278441505888944 (lowBits 34 (2239978126/97)) (by decide +kernel) (by decide +kernel)
    have check_2411 : ∃ v : ZMod 280236943409483, ((12432919829763 : ZMod 280236943409483)^(2239978126/2411)-1)*v=1 :=
      unit_check 280236943409483 12432919829763 (2239978126/2411) 218506149182973 (lowBits 34 (2239978126/2411)) (by decide +kernel) (by decide +kernel)
    have check_4789 : ∃ v : ZMod 280236943409483, ((12432919829763 : ZMod 280236943409483)^(2239978126/4789)-1)*v=1 :=
      unit_check 280236943409483 12432919829763 (2239978126/4789) 180039765903768 (lowBits 34 (2239978126/4789)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_97
    · exact check_2411
    · exact check_4789

#print axioms prime_280236943409483
end A154258.OptimalPrimeGraph
