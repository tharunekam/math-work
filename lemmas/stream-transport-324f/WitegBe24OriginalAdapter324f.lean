import WitegOrdinaryBatch32Be24
import WitegBe24Inputs324f

theorem WitegBe24Inputs324f.checked :
    WitegNumericInstructions.verify .ordinary WitegBe24Inputs324f.bases WitegBe24Inputs324f.cells = true :=
  WitegOrdinaryBatch32.checked_cells
#print axioms WitegBe24Inputs324f.checked
