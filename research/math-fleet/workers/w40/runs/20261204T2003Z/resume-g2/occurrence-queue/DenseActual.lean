import Geometry
import QueueEntries
namespace W40DenseTreeGeometry
def actual (i : Nat) :=
  match W40QueueEntries.inputs i with
  | none => false
  | some (a,b,ids,p) => checked a b ids p
end W40DenseTreeGeometry
