import ElementaryOrder
import OptimalOrder001
import OptimalOrder283

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_2106912713687607397478923417049729 : Nat.Prime 2106912713687607397478923417049729 := by
  apply prime_from_factor_list (F:=2106912713687607397478923417049728) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,2,16460255575684432792804089195701] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_16460255575684432792804089195701
  · exact power_one (lowBits 113 2106912713687607397478923417049728) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 2106912713687607397478923417049729, ((3 : ZMod 2106912713687607397478923417049729)^(2106912713687607397478923417049728/2)-1)*v=1 :=
      unit_check 2106912713687607397478923417049729 3 (2106912713687607397478923417049728/2) 1053456356843803698739461708524864 (lowBits 113 (2106912713687607397478923417049728/2)) (by decide +kernel) (by decide +kernel)
    have check_16460255575684432792804089195701 : ∃ v : ZMod 2106912713687607397478923417049729, ((3 : ZMod 2106912713687607397478923417049729)^(2106912713687607397478923417049728/16460255575684432792804089195701)-1)*v=1 :=
      unit_check 2106912713687607397478923417049729 3 (2106912713687607397478923417049728/16460255575684432792804089195701) 1271450427970424647342951563280641 (lowBits 113 (2106912713687607397478923417049728/16460255575684432792804089195701)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_16460255575684432792804089195701

#print axioms prime_2106912713687607397478923417049729
end A154258.OptimalPrimeGraph
