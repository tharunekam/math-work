import ElementaryOrder
import OptimalOrder001
import OptimalOrder203
import OptimalOrder204
import OptimalOrder207

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_4086820483520420611883927 : Nat.Prime 4086820483520420611883927 := by
  apply prime_from_factor_list (F:=4086820483520420611883926) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,53,31249,1233796608591979279] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_53
    · exact prime_31249
    · exact prime_1233796608591979279
  · exact power_one (lowBits 84 4086820483520420611883926) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 4086820483520420611883927, ((5 : ZMod 4086820483520420611883927)^(4086820483520420611883926/2)-1)*v=1 :=
      unit_check 4086820483520420611883927 5 (4086820483520420611883926/2) 2043410241760210305941963 (lowBits 84 (4086820483520420611883926/2)) (by decide +kernel) (by decide +kernel)
    have check_53 : ∃ v : ZMod 4086820483520420611883927, ((5 : ZMod 4086820483520420611883927)^(4086820483520420611883926/53)-1)*v=1 :=
      unit_check 4086820483520420611883927 5 (4086820483520420611883926/53) 3641047598489649704913770 (lowBits 84 (4086820483520420611883926/53)) (by decide +kernel) (by decide +kernel)
    have check_31249 : ∃ v : ZMod 4086820483520420611883927, ((5 : ZMod 4086820483520420611883927)^(4086820483520420611883926/31249)-1)*v=1 :=
      unit_check 4086820483520420611883927 5 (4086820483520420611883926/31249) 843350245013959938256615 (lowBits 84 (4086820483520420611883926/31249)) (by decide +kernel) (by decide +kernel)
    have check_1233796608591979279 : ∃ v : ZMod 4086820483520420611883927, ((5 : ZMod 4086820483520420611883927)^(4086820483520420611883926/1233796608591979279)-1)*v=1 :=
      unit_check 4086820483520420611883927 5 (4086820483520420611883926/1233796608591979279) 974532821609562215420791 (lowBits 84 (4086820483520420611883926/1233796608591979279)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_53
    · exact check_31249
    · exact check_1233796608591979279

#print axioms prime_4086820483520420611883927
end A154258.OptimalPrimeGraph
