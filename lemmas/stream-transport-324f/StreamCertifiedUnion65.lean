import StreamCertifiedRemainder324f
import WitegUnion65Bridge324f

namespace WitegUnion65Bridge324f
open WitegNumericInstructions WitegNumericRemainder324f WitegRejectedCover

theorem ordinary_iff_784
    (be24 : verify .ordinary WitegBe24Inputs324f.bases WitegBe24Inputs324f.cells = true) :
    verify .ordinary ordinaryRows ordinaryCells = true ↔
      (remaining selected65).all (accepts .ordinary) = true :=
  ordinary_from_816.trans (ordinary_816_iff_784 be24)

theorem finish_from_784_and_six
    (be24 : verify .ordinary WitegBe24Inputs324f.bases WitegBe24Inputs324f.cells = true)
    (ordinary : (remaining selected65).all (accepts .ordinary) = true)
    (six : verify .sixHoles sixHoleRows sixHolesCells = true) : RowsClosed :=
  finish ((ordinary_iff_784 be24).mpr ordinary) six

#print axioms ordinary_iff_784
#print axioms finish_from_784_and_six
end WitegUnion65Bridge324f
