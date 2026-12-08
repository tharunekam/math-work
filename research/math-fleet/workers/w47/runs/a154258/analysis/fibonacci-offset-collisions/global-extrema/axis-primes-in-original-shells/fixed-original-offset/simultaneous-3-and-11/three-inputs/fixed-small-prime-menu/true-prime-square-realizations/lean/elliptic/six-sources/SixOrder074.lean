import ElementaryOrder
import SixOrder001
import SixOrder029
import SixOrder071
import SixOrder072
import SixOrder073

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_3057731856502959976811 : Nat.Prime 3057731856502959976811 := by
  apply prime_from_factor_list (F:=5147556539530) (w:=2007972028549935966247) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,5,887,13007,44617] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_5
    · exact prime_887
    · exact prime_13007
    · exact prime_44617
  · exact power_one (lowBits 45 5147556539530) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 3057731856502959976811, ((2007972028549935966247 : ZMod 3057731856502959976811)^(5147556539530/2)-1)*v=1 :=
      unit_check 3057731856502959976811 2007972028549935966247 (5147556539530/2) 1528865928251479988405 (lowBits 45 (5147556539530/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 3057731856502959976811, ((2007972028549935966247 : ZMod 3057731856502959976811)^(5147556539530/5)-1)*v=1 :=
      unit_check 3057731856502959976811 2007972028549935966247 (5147556539530/5) 2339410289322420764886 (lowBits 45 (5147556539530/5)) (by decide +kernel) (by decide +kernel)
    have check_887 : ∃ v : ZMod 3057731856502959976811, ((2007972028549935966247 : ZMod 3057731856502959976811)^(5147556539530/887)-1)*v=1 :=
      unit_check 3057731856502959976811 2007972028549935966247 (5147556539530/887) 241089536477337937683 (lowBits 45 (5147556539530/887)) (by decide +kernel) (by decide +kernel)
    have check_13007 : ∃ v : ZMod 3057731856502959976811, ((2007972028549935966247 : ZMod 3057731856502959976811)^(5147556539530/13007)-1)*v=1 :=
      unit_check 3057731856502959976811 2007972028549935966247 (5147556539530/13007) 2106387606936913259521 (lowBits 45 (5147556539530/13007)) (by decide +kernel) (by decide +kernel)
    have check_44617 : ∃ v : ZMod 3057731856502959976811, ((2007972028549935966247 : ZMod 3057731856502959976811)^(5147556539530/44617)-1)*v=1 :=
      unit_check 3057731856502959976811 2007972028549935966247 (5147556539530/44617) 310189614577607328311 (lowBits 45 (5147556539530/44617)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_5
    · exact check_887
    · exact check_13007
    · exact check_44617

#print axioms prime_3057731856502959976811
end A154258.SixPrimeGraph
