import TripleChecks00
import TripleChecks01
import TripleChecks02
import TripleChecks03
import TripleChecks04
import TripleChecks05
import TripleChecks06
import TripleChecks07
import TripleChecks08
import TripleChecks09
import TripleChecks10
import TripleChecks11
import TripleChecks12
import TripleChecks13
import TripleChecks14
import TripleChecks15
import TripleChecks16
import TripleChecks17
import TripleChecks18
import TripleChecks19
import TripleChecks20
import TripleChecks21
import TripleChecks22
import TripleChecks23
import TripleChecks24
import TripleChecks25
import TripleChecks26
namespace PentominoTripleTable

def verified : Nat→Bool
  | 0 => true
  | k+1 => verified k && rowOk k

theorem visited {a k : Nat} (ok : verified k=true) (bound : a<k) : rowOk a=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h := Bool.and_eq_true_iff.mp ok
    by_cases same : a=k
    · simpa only [same] using h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 20000 in
theorem all_rows : verified 81=true := by
  simp only [verified,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,Bool.and_self]

theorem listed_or_refuted {a b k : Nat} (av : a<81) (bv : b<81) (ordered : a<b)
    (kv : k<225) (law : (k<81 ∧ b<k) ∨ (81≤k ∧ PentominoNinePairTable.accepted a b=true)) :
    listed a b k=true ∨ PentominoCornerSearch.check PentominoDirectDouble.core
      PentominoDirectDouble.ways node 53 (root a b k) (marked a b k)=true := by
  have p := List.all_eq_true.mp (visited all_rows av) b (List.mem_range.mpr bv)
  have lo : ¬b≤a := by omega
  have hh : (third b (PentominoNinePairTable.accepted a b)).all (entryOk a b)=true := by
    simpa [pairOk,lo] using p
  have row := List.all_eq_true.mp hh k (eligible bv kv law)
  have both := Bool.and_eq_true_iff.mp row
  cases accept : accepted a b k with
  | false =>
    right
    simpa [valid,accept] using both.1
  | true =>
    left
    simpa [accept] using both.2

end PentominoTripleTable
#print axioms PentominoTripleTable.listed_or_refuted
