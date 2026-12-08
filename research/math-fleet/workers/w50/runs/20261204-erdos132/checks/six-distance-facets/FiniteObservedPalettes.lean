import SingleStarFive

namespace Erdos132.SingleStarPrefix
open Erdos132.SixRootMasks (names)

/-- Physical palettes need only be injective on their own finitely many realized
colors. No extension of either palette to a globally injective natural-indexed
sequence is required. -/
theorem key_of_finite_observations {α : Type} [DecidableEq α] {k l : Nat}
    (a : List (Fin k)) (b : List (Fin l)) (x : Fin k → α) (y : Fin l → α)
    (ix : Function.Injective x) (iy : Function.Injective y) (observed : a.map x=b.map y) :
    chartKey (a.map Fin.val)=chartKey (b.map Fin.val) := by
  have left : names [] (a.map x)=names [] a := Erdos132.SixRootMasks.names_map ix [] a
  have right : names [] (b.map y)=names [] b := Erdos132.SixRootMasks.names_map iy [] b
  have equality := congrArg (names ([] : List α)) observed
  rw [left,right] at equality
  have ak : names [] (a.map Fin.val)=names [] a :=
    Erdos132.SixRootMasks.names_map (fun _ _ h => Fin.ext h) [] a
  have bl : names [] (b.map Fin.val)=names [] b :=
    Erdos132.SixRootMasks.names_map (fun _ _ h => Fin.ext h) [] b
  simp only [chartKey,ak,bl,equality]

end Erdos132.SingleStarPrefix
#print axioms Erdos132.SingleStarPrefix.key_of_finite_observations
