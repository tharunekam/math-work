import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder120
import OptimalOrder121
import OptimalOrder122

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_36009128162150027822401 : Nat.Prime 36009128162150027822401 := by
  apply prime_from_factor_list (F:=1258499025600) (w:=15860490411508464180631) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,3,5,5,43,349,17471] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_43
    · exact prime_349
    · exact prime_17471
  · exact power_one (lowBits 43 1258499025600) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 36009128162150027822401, ((15860490411508464180631 : ZMod 36009128162150027822401)^(1258499025600/2)-1)*v=1 :=
      unit_check 36009128162150027822401 15860490411508464180631 (1258499025600/2) 18004564081075013911200 (lowBits 43 (1258499025600/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 36009128162150027822401, ((15860490411508464180631 : ZMod 36009128162150027822401)^(1258499025600/3)-1)*v=1 :=
      unit_check 36009128162150027822401 15860490411508464180631 (1258499025600/3) 23102361893890399753439 (lowBits 43 (1258499025600/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 36009128162150027822401, ((15860490411508464180631 : ZMod 36009128162150027822401)^(1258499025600/5)-1)*v=1 :=
      unit_check 36009128162150027822401 15860490411508464180631 (1258499025600/5) 23773208023544502306662 (lowBits 43 (1258499025600/5)) (by decide +kernel) (by decide +kernel)
    have check_43 : ∃ v : ZMod 36009128162150027822401, ((15860490411508464180631 : ZMod 36009128162150027822401)^(1258499025600/43)-1)*v=1 :=
      unit_check 36009128162150027822401 15860490411508464180631 (1258499025600/43) 31042163036075097937951 (lowBits 43 (1258499025600/43)) (by decide +kernel) (by decide +kernel)
    have check_349 : ∃ v : ZMod 36009128162150027822401, ((15860490411508464180631 : ZMod 36009128162150027822401)^(1258499025600/349)-1)*v=1 :=
      unit_check 36009128162150027822401 15860490411508464180631 (1258499025600/349) 33960533322174975491734 (lowBits 43 (1258499025600/349)) (by decide +kernel) (by decide +kernel)
    have check_17471 : ∃ v : ZMod 36009128162150027822401, ((15860490411508464180631 : ZMod 36009128162150027822401)^(1258499025600/17471)-1)*v=1 :=
      unit_check 36009128162150027822401 15860490411508464180631 (1258499025600/17471) 24359293054212075595683 (lowBits 43 (1258499025600/17471)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_5
    · exact check_5
    · exact check_43
    · exact check_349
    · exact check_17471

#print axioms prime_36009128162150027822401
end A154258.OptimalPrimeGraph
