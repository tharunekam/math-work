import ElementaryOrder
import OptimalOrder001
import OptimalOrder017
import OptimalOrder009
import OptimalOrder400

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1488918799760245829 : Nat.Prime 1488918799760245829 := by
  apply prime_from_factor_list (F:=1488918799760245828) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,13,19,1507002833765431] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_1507002833765431
  · exact power_one (lowBits 63 1488918799760245828) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1488918799760245829, ((2 : ZMod 1488918799760245829)^(1488918799760245828/2)-1)*v=1 :=
      unit_check 1488918799760245829 2 (1488918799760245828/2) 744459399880122914 (lowBits 63 (1488918799760245828/2)) (by decide +kernel) (by decide +kernel)
    have check_13 : ∃ v : ZMod 1488918799760245829, ((2 : ZMod 1488918799760245829)^(1488918799760245828/13)-1)*v=1 :=
      unit_check 1488918799760245829 2 (1488918799760245828/13) 1271646851483316941 (lowBits 63 (1488918799760245828/13)) (by decide +kernel) (by decide +kernel)
    have check_19 : ∃ v : ZMod 1488918799760245829, ((2 : ZMod 1488918799760245829)^(1488918799760245828/19)-1)*v=1 :=
      unit_check 1488918799760245829 2 (1488918799760245828/19) 780750504299084390 (lowBits 63 (1488918799760245828/19)) (by decide +kernel) (by decide +kernel)
    have check_1507002833765431 : ∃ v : ZMod 1488918799760245829, ((2 : ZMod 1488918799760245829)^(1488918799760245828/1507002833765431)-1)*v=1 :=
      unit_check 1488918799760245829 2 (1488918799760245828/1507002833765431) 1032445646814108789 (lowBits 63 (1488918799760245828/1507002833765431)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_13
    · exact check_19
    · exact check_1507002833765431

#print axioms prime_1488918799760245829
end A154258.OptimalPrimeGraph
