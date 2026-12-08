import ConicGenericLocationCore
import ConicObserverDecisionTree

namespace Erdos132.ConicGeneric
open Erdos132.ConicForest (Leaf)
open Erdos132.ConicReduction (Reduction valid)
open Erdos132.RealRootCover (Coeffs agree)

inductive Route where
  | chart (i : Nat)
  | exceptional (i : Nat)

abbrev Routed := Leaf × Route

def routeOK (sites : List Entry) (ws : List Reduction) (r : Routed) : Bool :=
  match r.2 with
  | .chart i =>
    match sites[i]? with
    | some e => decide (r.1.1=e.chart.word) && agree r.1.2 []
    | none => false
  | .exceptional i =>
    match ws[i]? with
    | some w => agree r.1.2 w.raw
    | none => false

def dispatch (excluded : List Coeffs) (sites : List Entry) (ws : List Reduction)
    (records : List Routed) : Bool :=
  ws.all (fun w=>valid excluded w && agree w.out [1]) && records.all (routeOK sites ws)

end Erdos132.ConicGeneric
