prelude
import FleetHelpers.MarkedExamples.Core

namespace FleetHelpers.MarkedRows
open FleetHelpers.MarkedExamples
noncomputable section

def header (H : Family) (marked : Nat) : Bool :=
  H.links.size == H.order*H.order && H.centre < H.order && H.destinations < 2^H.order &&
  !(H.destinations.testBit H.centre) &&
  ((List.range H.order).filter (fun i => H.destinations.testBit i)).length == marked

/-- The first component checks every triple beginning at this vertex and every
third-neighbour intersection. The second counts increasing edges beginning here. -/
def rowValue (H : Family) (i : Nat) : Bool × Nat :=
  let vs := List.range H.order
  let valid := vs.all (fun j =>
    link H i j < 2^H.order && link H i j == link H j i &&
    (!H.destinations.testBit i || !H.destinations.testBit j || !edge H H.centre i j) &&
    vs.all (fun k => edge H i j k == edge H i k j &&
      (!edge H i j k || (i != j && j != k && i != k &&
        (link H i j &&& link H i k &&& link H j k) == 0))))
  let count := (vs.flatMap (fun j =>
    (vs.filter (fun k => i < j && j < k && edge H i j k)))).length
  (valid,count)

def sumRows (H : Family) : List Nat → Bool × Nat
  | [] => (true,0)
  | i :: rest =>
    let x := rowValue H i
    let y := sumRows H rest
    (x.1 && y.1,x.2+y.2)

def certified (H : Family) (edges marked : Nat) : Prop :=
  header H marked = true ∧ sumRows H (List.range H.order) = (true,edges)

end
end FleetHelpers.MarkedRows
