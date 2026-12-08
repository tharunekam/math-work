import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder324

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_8231788194637417 : Nat.Prime 8231788194637417 := by
  apply prime_from_factor_list (F:=8231788194637416) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,3,342991174776559] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_342991174776559
  · exact power_one (lowBits 55 8231788194637416) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 8231788194637417, ((5 : ZMod 8231788194637417)^(8231788194637416/2)-1)*v=1 :=
      unit_check 8231788194637417 5 (8231788194637416/2) 4115894097318708 (lowBits 55 (8231788194637416/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 8231788194637417, ((5 : ZMod 8231788194637417)^(8231788194637416/3)-1)*v=1 :=
      unit_check 8231788194637417 5 (8231788194637416/3) 6472867606147392 (lowBits 55 (8231788194637416/3)) (by decide +kernel) (by decide +kernel)
    have check_342991174776559 : ∃ v : ZMod 8231788194637417, ((5 : ZMod 8231788194637417)^(8231788194637416/342991174776559)-1)*v=1 :=
      unit_check 8231788194637417 5 (8231788194637416/342991174776559) 2917574482312786 (lowBits 55 (8231788194637416/342991174776559)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_342991174776559

#print axioms prime_8231788194637417
end A154258.OptimalPrimeGraph
