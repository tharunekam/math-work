import DoubleRows0
import DoubleRows1
import DoubleRows2
import DoubleRows3
import DoubleRows4
import DoubleRows5
import DoubleRows6
import DoubleRows7
import DoubleRows8
namespace PentominoDirectDouble

def complete : Nat→Bool
  | 0 => true
  | a+1 => complete a && (List.range 81).all (good a)

theorem visited {a length : Nat} (done : complete length=true) (within : a<length) :
    (List.range 81).all (good a)=true := by
  induction length with
  | zero => omega
  | succ t ih =>
    have parts := Bool.and_eq_true_iff.mp done
    by_cases final : a=t
    · simpa only [final] using parts.2
    · exact ih parts.1 (by omega)

set_option maxRecDepth 20000 in
theorem complete_all : complete 81=true := by
  simp only [complete,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,Bool.and_self]

theorem table_reject {a b : Nat} (ha : a<81) (hb : b<81) (order : a<b)
    (bad : ordinary a b=false) :
    PentominoCornerSearch.check core ways node 44 (root a b) (marked a b)=true := by
  have all := visited complete_all ha
  have bit := List.all_eq_true.mp all b (List.mem_range.mpr hb)
  have lo : ¬b≤a := by omega
  simpa [good,lo,bad] using bit

end PentominoDirectDouble
#print axioms PentominoDirectDouble.table_reject
