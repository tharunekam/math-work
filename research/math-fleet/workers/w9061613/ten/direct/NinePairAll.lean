import NinePairRows0
import NinePairRows1
import NinePairRows2
import NinePairRows3
import NinePairRows4
import NinePairRows5
import NinePairRows6
import NinePairRows7
import NinePairRows8
namespace PentominoNinePairTable
def checked : Nat→Bool
  | 0 => true
  | a+1 => checked a && (List.range 81).all (good a)

theorem visited {a length : Nat} (ok : checked length=true) (bound : a<length) :
    (List.range 81).all (good a)=true := by
  induction length with
  | zero => omega
  | succ t ih =>
    have h := Bool.and_eq_true_iff.mp ok
    by_cases e : a=t
    · simpa only [e] using h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 20000 in
theorem all_rows : checked 81=true := by
  simp only [checked,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,Bool.and_self]

theorem rejected {a b : Nat} (av : a<81) (bv : b<81) (order : a<b) (bad : accepted a b=false) :
    PentominoCornerSearch.check core PentominoDirectDouble.ways node 21 (root a b)
      (PentominoDirectDouble.marked a b)=true := by
  have output := List.all_eq_true.mp (visited all_rows av) b (List.mem_range.mpr bv)
  have lo : ¬b≤a := by omega
  simpa [good,lo,bad] using output

end PentominoNinePairTable
#print axioms PentominoNinePairTable.rejected
