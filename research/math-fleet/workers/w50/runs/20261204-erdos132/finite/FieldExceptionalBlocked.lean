import FieldExceptionalLeafGeometry
namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables

def Blocked (n : Nat) (d : Diagram) : Prop :=
  ∀ {A : Finset Plane} {n₀ : Nat} {x : Nat → Plane} {R : Nat → ℝ},
    ElevenCoreContext A n₀ x R → (∀ C⊆A,avoids C (R 4) → C.card≤n) →
    ∀ f : Fin d.size ↪ Plane,(∀ i,f i∈A) → Actual d f R → False
end Erdos132.FieldTables.Exceptional.Leaves
