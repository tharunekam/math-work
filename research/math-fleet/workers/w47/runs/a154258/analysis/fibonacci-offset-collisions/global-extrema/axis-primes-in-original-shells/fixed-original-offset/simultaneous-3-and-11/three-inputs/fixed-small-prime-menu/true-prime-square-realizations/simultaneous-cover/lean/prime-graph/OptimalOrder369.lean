import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder010
import OptimalOrder368

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_11458778983 : Nat.Prime 11458778983 := by
  apply prime_from_factor_list (F:=11458778982) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,7,272828071] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_272828071
  · exact power_one (lowBits 36 11458778982) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 11458778983, ((5 : ZMod 11458778983)^(11458778982/2)-1)*v=1 :=
      unit_check 11458778983 5 (11458778982/2) 5729389491 (lowBits 36 (11458778982/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 11458778983, ((5 : ZMod 11458778983)^(11458778982/3)-1)*v=1 :=
      unit_check 11458778983 5 (11458778982/3) 5983133102 (lowBits 36 (11458778982/3)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 11458778983, ((5 : ZMod 11458778983)^(11458778982/7)-1)*v=1 :=
      unit_check 11458778983 5 (11458778982/7) 2189068289 (lowBits 36 (11458778982/7)) (by decide +kernel) (by decide +kernel)
    have check_272828071 : ∃ v : ZMod 11458778983, ((5 : ZMod 11458778983)^(11458778982/272828071)-1)*v=1 :=
      unit_check 11458778983 5 (11458778982/272828071) 772194895 (lowBits 36 (11458778982/272828071)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_7
    · exact check_272828071

#print axioms prime_11458778983
end A154258.OptimalPrimeGraph
