prelude
import RamseyPaleyIntegralMinor

namespace Erdos77PaleyMinor

open Erdos77PaleyBase

def graphEntry (i j : Fin 17) : Int := if red i.val j.val then 1 else 0

def interpolate (A : Fin 17 → Fin 17 → Int) (v x y : Fin 17) : Int :=
  ((List.finRange 8).map (fun h =>
    ((List.finRange 8).map (fun g => A x (col v g) * inverse g h)).sum * A (row v h) y)).sum

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem inverse_left : ∀ (i j : Fin 8),
    ((List.finRange 8).map (fun h => inverse i h * entry h j)).sum = if i=j then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Over the integers every puncture predicts diagonal entry four. -/
theorem forced_integer : ∀ v : Fin 17, interpolate graphEntry v v v = 4 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Once all diagonal entries equal four, interpolation at row 8, column 5,
with puncture 10, predicts four where the actual graph entry is zero. -/
theorem incompatible_integer :
    interpolate (fun i j => if i=j then 4 else graphEntry i j) 10 8 5 = 4 ∧ graphEntry 8 5=0 := by
  decide +kernel

end Erdos77PaleyMinor

#print axioms Erdos77PaleyMinor.inverse_left
#print axioms Erdos77PaleyMinor.forced_integer
#print axioms Erdos77PaleyMinor.incompatible_integer
