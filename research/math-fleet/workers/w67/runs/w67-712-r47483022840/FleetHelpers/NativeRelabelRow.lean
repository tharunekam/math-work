import FleetHelpers.WordRelabel

namespace FleetHelpers.NativeRelabelRow
open FleetHelpers.WordRelabel FleetHelpers.CoreDegreeFrontier

set_option maxRecDepth 40000
set_option maxHeartbeats 24000000
set_option Elab.async false

def old : Nat := 652956666410807996822830629006687683182320922001794600480453467870
def link : Nat := 61002367891649678317
def target : Nat := 7569183843808491427462911192378970709706477511136786161391040306076615422660347248350
def word : Nat := 3530100030321168

theorem checked : check 12 old link target word = true := by decide +kernel

theorem relabels (edge : Nat → Prop) :
    (∃ t ∈ extendRows 12 (active (triples 12) old) (active (pairs 12) link),
      ∀ v, edge v ↔ ∃ u ∈ t, digit word u = v) ↔
      Realizes (active (triples 13) target) edge :=
  (reflects 12 old link target word checked).2 edge

#print axioms relabels
end FleetHelpers.NativeRelabelRow
