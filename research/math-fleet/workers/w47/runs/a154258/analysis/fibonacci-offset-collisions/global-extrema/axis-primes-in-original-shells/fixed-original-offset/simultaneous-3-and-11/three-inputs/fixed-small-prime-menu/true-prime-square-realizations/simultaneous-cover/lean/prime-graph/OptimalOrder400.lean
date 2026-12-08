import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder397
import OptimalOrder398
import OptimalOrder399

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1507002833765431 : Nat.Prime 1507002833765431 := by
  apply prime_from_factor_list (F:=555884483130) (w:=805733433480887) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,3,3,5,439,1973,2377] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_439
    · exact prime_1973
    · exact prime_2377
  · exact power_one (lowBits 42 555884483130) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1507002833765431, ((805733433480887 : ZMod 1507002833765431)^(555884483130/2)-1)*v=1 :=
      unit_check 1507002833765431 805733433480887 (555884483130/2) 753501416882715 (lowBits 42 (555884483130/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1507002833765431, ((805733433480887 : ZMod 1507002833765431)^(555884483130/3)-1)*v=1 :=
      unit_check 1507002833765431 805733433480887 (555884483130/3) 377268830512195 (lowBits 42 (555884483130/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 1507002833765431, ((805733433480887 : ZMod 1507002833765431)^(555884483130/5)-1)*v=1 :=
      unit_check 1507002833765431 805733433480887 (555884483130/5) 1006981692061066 (lowBits 42 (555884483130/5)) (by decide +kernel) (by decide +kernel)
    have check_439 : ∃ v : ZMod 1507002833765431, ((805733433480887 : ZMod 1507002833765431)^(555884483130/439)-1)*v=1 :=
      unit_check 1507002833765431 805733433480887 (555884483130/439) 1441266358641246 (lowBits 42 (555884483130/439)) (by decide +kernel) (by decide +kernel)
    have check_1973 : ∃ v : ZMod 1507002833765431, ((805733433480887 : ZMod 1507002833765431)^(555884483130/1973)-1)*v=1 :=
      unit_check 1507002833765431 805733433480887 (555884483130/1973) 78448618465675 (lowBits 42 (555884483130/1973)) (by decide +kernel) (by decide +kernel)
    have check_2377 : ∃ v : ZMod 1507002833765431, ((805733433480887 : ZMod 1507002833765431)^(555884483130/2377)-1)*v=1 :=
      unit_check 1507002833765431 805733433480887 (555884483130/2377) 724607927367536 (lowBits 42 (555884483130/2377)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_3
    · exact check_5
    · exact check_439
    · exact check_1973
    · exact check_2377

#print axioms prime_1507002833765431
end A154258.OptimalPrimeGraph
