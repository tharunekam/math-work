import StreamClosedUnion65
import H3AfterTwo

/-! Reduce the two Boolean goals to the remaining 783 ordinary and 72 six-hole pairs. -/
namespace H3Linked
open WitegNumericInstructions WitegNumericRemainder324f WitegRejectedCover H3AfterTwo

theorem ordinary :
    verify .ordinary ordinaryRows ordinaryCells = true ↔
      leftOrdinary.all (accepts .ordinary) = true :=
  WitegClosedUnion65.ordinary_iff_784.trans stepOrdinary

theorem both :
    (verify .ordinary ordinaryRows ordinaryCells = true ∧
      verify .sixHoles sixHoleRows sixHolesCells = true) ↔
    (leftOrdinary.all (accepts .ordinary) = true ∧
      leftSix.all (accepts .sixHoles) = true) :=
  and_congr ordinary stepSix

theorem from_855
    (o : leftOrdinary.all (accepts .ordinary) = true)
    (s : leftSix.all (accepts .sixHoles) = true) : RowsClosed :=
  finishWith65 WitegClosedUnion65.ordinary_iff_784 o s

#print axioms ordinary
#print axioms both
#print axioms from_855
end H3Linked
