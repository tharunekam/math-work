import Mathlib.Tactic

namespace FleetHelpers.Marked272Example
abbrev V := Fin 15
def links : List (List ℕ) := [[0,2016,2016,32656,2024,30742,12310,30750,30750,31774,31262,30632,12264,8168,4008],[2016,0,1952,32656,1960,30805,1953,30813,30813,30813,30813,30632,12200,8104,4008],[2016,1952,0,32656,1960,30803,1953,30811,30811,30811,30811,30632,12200,8104,4008],[32656,32656,32656,0,30823,32656,32656,1895,1767,487,487,119,16503,16503,12407],[2024,1960,1960,30823,0,1999,1961,30823,30823,30823,30823,30600,12168,8072,3976],[30742,30805,30803,32656,1999,0,30742,30744,30744,31768,31256,1999,1999,1999,1999],[12310,1953,1953,32656,1961,30742,0,30750,30750,31774,31262,30632,4009,4009,4008],[30750,30813,30811,1895,30823,30744,30750,0,30728,31752,31240,1911,1911,1911,1911],[30750,30813,30811,1767,30823,30744,30750,30728,0,31752,31240,1783,1783,1783,1783],[31774,30813,30811,487,30823,31768,31774,31752,31752,0,481,503,16887,16887,12791],[31262,30813,30811,487,30823,31256,31262,31240,31240,481,0,503,16887,16887,12791],[30632,30632,30632,119,30600,1999,30632,1911,1783,503,503,0,16471,16471,12375],[12264,12200,12200,16503,12168,1999,4009,1911,1783,16887,16887,16471,0,23,3592],[8168,8104,8104,16503,8072,1999,4009,1911,1783,16887,16887,16471,23,0,3592],[4008,4008,4008,12407,3976,1999,4008,1911,1783,12791,12791,12375,3592,3592,0]]
def edge (i j k : V) : Bool := ((links.getD i.val []).getD j.val 0).testBit k.val
def centre : V := 14
def destinations : Finset V := {0,1,2,4,6,12,13}
def labels : List V := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def increasing : List (V×V×V) := labels.flatMap (fun i=>(labels.filter (fun j=>decide (i<j))).flatMap
  (fun j=>(labels.filter (fun k=>decide (j<k))).map (fun k=>(i,j,k))))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem edge_count : (increasing.filter (fun (i,j,k)=>edge i j k)).length=272 := by decide +kernel
theorem symmetric : ∀ i j k : V,edge i j k=edge j i k ∧ edge i j k=edge i k j := by decide +kernel
theorem distinct : ∀ i j k : V,edge i j k=true → i≠j ∧ j≠k ∧ i≠k := by decide +kernel
theorem tetrahedron_free : ∀ a b c d : V,a<b → b<c → c<d →
    ¬(edge a b c=true ∧ edge a b d=true ∧ edge a c d=true ∧ edge b c d=true) := by decide +kernel
theorem marked_card : destinations.card=7 ∧ centre∉destinations := by decide +kernel
theorem independent : ∀ a∈destinations,∀ b∈destinations,edge centre a b=false := by decide +kernel

end FleetHelpers.Marked272Example
