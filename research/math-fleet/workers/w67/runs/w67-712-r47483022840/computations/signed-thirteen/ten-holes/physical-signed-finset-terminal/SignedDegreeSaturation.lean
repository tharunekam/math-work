prelude
import FleetHelpers.ThreeVertexSignedRestriction

namespace FleetHelpers.SignedDegreeSaturation
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.SignedPairRestriction
open FleetHelpers.SignedPairIncidence
open FleetHelpers.ExceptionalSignedPair
open FleetHelpers.ThreeVertexSignedRestriction

def withoutOne (n i : Nat) (p : Nat → Bool) := edgeCount n (fun t => p t && !vertex i t)
def signedOne (n i : Nat) (p h : Nat → Bool) : Int := (withoutOne n i p:Int)-(withoutOne n i h:Int)

theorem onePartition (n i : Nat) (p : Nat → Bool) : withoutOne n i p+pointCount n i p=edgeCount n p := by
  unfold withoutOne pointCount edgeCount
  rw [←splitSum]
  apply sumEqual
  intro t ht
  cases a:p t <;> cases b:vertex i t <;> simp [indicator,a,b]

theorem signedPartition (n i : Nat) (p h : Nat → Bool) :
    signedOne n i p h+signedPoint n i p h=signedSize n p h := by
  have a := onePartition n i p
  have b := onePartition n i h
  unfold signedOne signedPoint signedSize
  omega

def vertexGeometry (n : Nat) : Bool :=
  every (fun t => sumBy (fun j => indicator (vertex j) t) (List.range n)==3) (masks n 3)

theorem vertexSum (n : Nat) (p : Nat → Bool) (geom : vertexGeometry n=true) :
    sumBy (fun j => pointCount n j p) (List.range n)=3*edgeCount n p := by
  unfold pointCount edgeCount
  rw [exchange]
  let f := indicator p
  have three : 3*sumBy f (masks n 3)=sumBy (fun t => f t+(f t+f t)) (masks n 3) := by
    rw [splitSum,splitSum]; omega
  change _=3*sumBy f (masks n 3)
  rw [three]
  apply sumEqual
  intro t ht
  have base : sumBy (fun j => indicator (vertex j) t) (List.range n)=3 := by simpa using everyMem geom ht
  cases e:p t with
  | false => simp [f,indicator,e,sumZero]
  | true =>
    have equal (j : Nat) (_hj : j∈List.range n) :
        indicator (fun s => p s && vertex j s) t=indicator (vertex j) t := by simp [indicator,e]
    rw [sumEqual _ _ _ equal,base]
    simp [f,indicator,e]

def lower (i : Nat) : Nat := if i<2 then 38 else 37

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem vertexThirteen : vertexGeometry 13=true := by decide +kernel
theorem sumLower : sumBy lower (List.range 13)=483 := by decide +kernel

theorem exactDegrees (p h : Nat → Bool) (mass : signedSize 13 p h=161)
    (oneCap : ∀ i, i<13 → signedOne 13 i p h≤124)
    (left : 38≤signedPoint 13 0 p h) (right : 38≤signedPoint 13 1 p h)
    (i : Nat) (valid : i<13) : signedPoint 13 i p h=(if i<2 then 38 else 37) := by
  have bounds (j : Nat) (hj:j∈List.range 13) :
      pointCount 13 j h+lower j≤pointCount 13 j p := by
    have cut := oneCap j (List.mem_range.mp hj)
    have eq := signedPartition 13 j p h
    by_cases small : j<2
    · have opts : j=0 ∨ j=1 := by omega
      unfold signedPoint at left right
      rcases opts with rfl | rfl <;> simp [lower] <;> omega
    · unfold signedPoint at eq
      simp [lower,small]; omega
  have old := vertexSum 13 p vertexThirteen
  have holes := vertexSum 13 h vertexThirteen
  have sumEq : sumBy (fun j => pointCount 13 j h+lower j) (List.range 13) =
      sumBy (fun j => pointCount 13 j p) (List.range 13) := by
    rw [splitSum,sumLower]
    unfold signedSize at mass
    omega
  have same := tightEntries _ _ _ bounds sumEq (List.mem_range.mpr valid)
  unfold signedPoint
  by_cases small : i<2 <;> simp [lower,small] at same ⊢ <;> omega

theorem physicalPattern {p h : Nat → Bool} (mass : signedSize 13 p h=161)
    (one : ∀ i,i<13 → signedOne 13 i p h≤124)
    (two : ∀ i j,i<13 → j<13 → i≠j → signedTwo 13 i j p h≤93)
    (a : 38≤signedPoint 13 0 p h) (b : 38≤signedPoint 13 1 p h) : Pattern p h :=
  ⟨mass,exactDegrees p h mass one a b,two⟩

theorem fullPhysicalTerminal (p h : Nat → Bool) (safe : Ordinary 13 p) (mass : signedSize 13 p h=161)
    (one : ∀ i,i<13 → signedOne 13 i p h≤124)
    (two : ∀ i j,i<13 → j<13 → i≠j → signedTwo 13 i j p h≤93)
    (a : 38≤signedPoint 13 0 p h) (b : 38≤signedPoint 13 1 p h)
    (limited : pointCount 13 0 h≤1) (ten : 10≤edgeCount 13 h)
    (shared : h 7168=true) (disjoint : p 7168=false) (x : pointCount 13 10 h≤2)
    (y : pointCount 13 11 h≤3) (z : pointCount 13 12 h≤3) : False :=
  commonHoleImpossible p h (physicalPattern mass one two a b) safe limited ten shared disjoint x y z

#print axioms onePartition
#print axioms signedPartition
#print axioms vertexSum
#print axioms exactDegrees
#print axioms physicalPattern
#print axioms fullPhysicalTerminal
end FleetHelpers.SignedDegreeSaturation
