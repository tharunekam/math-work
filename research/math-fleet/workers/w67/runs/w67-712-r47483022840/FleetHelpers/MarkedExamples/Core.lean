prelude
import Init.Core
import Init.Data.Array.Basic
import Init.Data.List.Range
import Init.Data.Nat.Bitwise.Basic

namespace FleetHelpers.MarkedExamples
noncomputable section

structure Family where
  order : Nat
  centre : Nat
  destinations : Nat
  links : Array Nat

def link (H : Family) (i j : Nat) : Nat := H.links[H.order * i + j]?.getD 0
def edge (H : Family) (i j k : Nat) : Bool := (link H i j).testBit k

def increasing (n : Nat) : List (Nat × Nat × Nat) :=
  let vs := List.range n
  vs.flatMap fun i => (vs.filter (fun j => i < j)).flatMap fun j =>
    (vs.filter (fun k => j < k)).map fun k => (i,j,k)

def valid (H : Family) (edges marked : Nat) : Bool :=
  let n := H.order
  let vs := List.range n
  let actual := (increasing n).filter (fun (i,j,k) => edge H i j k)
  H.links.size == n*n && H.centre < n && H.destinations < 2^n &&
  !(H.destinations.testBit H.centre) &&
  (vs.filter (fun i => H.destinations.testBit i)).length == marked &&
  actual.length == edges &&
  vs.all (fun i => vs.all (fun j =>
    link H i j < 2^n && link H i j == link H j i &&
    (!H.destinations.testBit i || !H.destinations.testBit j || !edge H H.centre i j) &&
    vs.all (fun k =>
      edge H i j k == edge H i k j &&
      (!edge H i j k || (i != j && j != k && i != k))))) &&
  actual.all (fun (i,j,k) =>
    (link H i j &&& link H i k &&& link H j k) == 0)

end
end FleetHelpers.MarkedExamples
