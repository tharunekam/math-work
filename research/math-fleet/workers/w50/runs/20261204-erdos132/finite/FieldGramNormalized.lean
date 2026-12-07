import FieldGramPhysical

namespace Erdos132.FieldReparam.Gram
open Erdos132.FourCoefficient (equation)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame (Realizes)
open Erdos132.PlanarGram (Plane)

/-- This predicate exposes only physical coordinates and the four original
squared lengths; each scale and primitive real root is produced by the proof. -/
abbrev NormalizedCore (m : Model) (x : Nat → Plane) (q : Fin 4 → ℝ) : Prop :=
  ∃ scale t : ℝ, 0<scale ∧ equation m.m t=0 ∧ Realizes m scale t x ∧
    ∀ k : Fin 4, q k=scale*FourCoefficient.eval (m.palette.getD k.val FieldSpoke.zero) t

end Erdos132.FieldReparam.Gram
