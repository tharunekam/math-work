import FieldExceptionalLeaves
import FieldCoreContext
namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.PlanarGram (Plane sqDist)

def Actual (d : Diagram) (f : Fin d.size ↪ Plane) (R : Nat → ℝ) : Prop :=
  ∀ i j,i≠j → sqDist (f i) (f j)=(R (d.edge i.val j.val))^2

end Erdos132.FieldTables.Exceptional.Leaves
