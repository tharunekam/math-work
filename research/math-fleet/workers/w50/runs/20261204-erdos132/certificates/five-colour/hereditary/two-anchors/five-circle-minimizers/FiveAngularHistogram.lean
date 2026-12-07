import DensePaletteHistogram
import DodecagonChords
import Mathlib.Tactic.FinCases

namespace Erdos132.FiveAngularHistogram
open DensePaletteHistogram FiveCircularDeck DodecagonChords PatternRestriction

def colour (u : Fin 4→Fin 12) (i j : Fin 5) : Fin 6 :=
  Fin.cases 1 (fun a=>Fin.cases 1 (fun b=>index (u a) (u b)) j) i

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- For a sorted four-subset, the 25-entry directed colour table divided by
two gives exactly the six-chord histogram with the four extra radius pairs. -/
theorem compares (a b c d : Fin 12) (order : a<b ∧ b<c ∧ c<d) :
    (light (colour ![a,b,c,d])).card=rareCount a.val b.val c.val d.val := by
  have indexed : ∀x y z w : Fin 12,x<y ∧ y<z ∧ z<w →
      (light (colour ![x,y,z,w])).card=rareCount x.val y.val z.val w.val := by
    intro x
    fin_cases x <;> decide +kernel
  exact indexed a b c d order

end Erdos132.FiveAngularHistogram
#print axioms Erdos132.FiveAngularHistogram.compares
