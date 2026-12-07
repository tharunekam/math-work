prelude
import FleetHelpers.ExceptionalDegreeExistence

namespace FleetHelpers.ArbitraryExceptionalPair
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.SignedPairRestriction
open FleetHelpers.SignedPairIncidence
open FleetHelpers.SignedDegreeSaturation
open FleetHelpers.ExceptionalDegreeExistence

def degreeModel (a b j : Nat) := if j=a ∨ j=b then 38 else 37
def rowModel (a b j : Nat) := if j=a ∨ j=b then 7 else 6
def atom (j x i : Nat) := if i=j then x else 0

theorem atomSum (xs : List Nat) (j x : Nat) : sumBy (atom j x) xs=sumBy (atom j 1) xs*x := by
  induction xs with
  | nil => simp [sumBy]
  | cons i xs ih =>
    simp only [sumBy,ih,Nat.add_mul]
    by_cases e : i=j <;> simp [atom,e]

def ledger (a b : Nat) : Bool :=
  (sumBy (degreeModel a b) (List.range 13)==483) &&
  (sumBy (atom b 1) (others 13 a)==1) &&
  (sumBy (fun j => if j=b then 0 else 7) (others 13 a)==77) &&
  every (fun j => sumBy (rowModel a b) (others 13 j)==74) ((others 13 a).filter (fun j => j!=b))

set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

theorem allLedger : every (fun a => every (ledger a) (others 13 a)) (List.range 13)=true := by decide +kernel

private theorem secondary {p h : Nat → Bool} (B : Bounds p h) (a b : Nat)
    (ha : a<13) (hb : b<13) (ab : a≠b) (da : signedPoint 13 a p h=38)
    (db : signedPoint 13 b p h=38) : signedPair 13 a b p h = -1 := by
  have inside : b∈others 13 a := by simp [others,hb,Ne.symm ab]
  have L : sumBy (degreeModel a b) (List.range 13)=483 ∧ sumBy (atom b 1) (others 13 a)=1 ∧
      sumBy (fun j => if j=b then 0 else 7) (others 13 a)=77 ∧
      every (fun j => sumBy (rowModel a b) (others 13 j)==74) ((others 13 a).filter (fun j => j!=b))=true := by
    simpa [ledger,and_assoc] using everyMem (everyMem allLedger (List.mem_range.mpr ha)) inside
  have lo (j : Nat) (hj : j∈List.range 13) : pointCount 13 j h+degreeModel a b j≤pointCount 13 j p := by
    have m := minimumDegree B j (List.mem_range.mp hj)
    by_cases e : j=a ∨ j=b
    · rcases e with rfl|rfl <;> unfold signedPoint at da db <;> simp [degreeModel] <;> omega
    · unfold signedPoint at m
      simp [degreeModel,e]; omega
  have cp := vertexSum 13 p vertexThirteen
  have ch := vertexSum 13 h vertexThirteen
  have mass := B.mass
  unfold signedSize at mass
  have eq : sumBy (fun j => pointCount 13 j h+degreeModel a b j) (List.range 13)=
      sumBy (fun j => pointCount 13 j p) (List.range 13) := by rw [splitSum,L.1]; omega
  have deg (j : Nat) (valid : j<13) : signedPoint 13 j p h=degreeModel a b j := by
    have u := tightEntries _ _ _ lo eq (List.mem_range.mpr valid)
    unfold signedPoint
    omega
  have cross (j : Nat) (jr : j∈others 13 a) (jb : j≠b) :
      pairCount 13 a j p=pairCount 13 a j h+7 := by
    have range : j∈List.range 13 ∧ j≠a := by simpa [others] using jr
    have ih : j∈(others 13 a).filter (fun v => v!=b) := by simp [jr,jb]
    have u : sumBy (rowModel a b) (others 13 j)=74 := by simpa using everyMem L.2.2.2 ih
    have dj := deg j (List.mem_range.mp range.1)
    simp [degreeModel,range.2,jb] at dj
    have bound (k : Nat) (hk : k∈others 13 j) : pairCount 13 j k p≤pairCount 13 j k h+rowModel a b k := by
      have r : k∈List.range 13 ∧ k≠j := by simpa [others] using hk
      have q := B.two j k (List.mem_range.mp range.1) (List.mem_range.mp r.1) (Ne.symm r.2)
      have id := physicalInclusionExclusion 13 j k p h
      have dk := deg k (List.mem_range.mp r.1)
      have mass' := B.mass
      unfold signedPair at id
      by_cases e : k=a ∨ k=b <;> simp [degreeModel,e] at dk <;> simp [rowModel,e] <;> omega
    have geom := everyMem allThirteen range.1
    have p1 := pairsSum 13 j p geom
    have h1 := pairsSum 13 j h geom
    have sat : sumBy (fun k => pairCount 13 j k p) (others 13 j)=
        sumBy (fun k => pairCount 13 j k h+rowModel a b k) (others 13 j) := by
      rw [splitSum,u]
      unfold signedPoint at dj
      omega
    have aj : a∈others 13 j := by simp [others,ha,Ne.symm range.2]
    have v := tightEntries _ _ _ bound sat aj
    rw [swapPair 13 a j p,swapPair 13 a j h]
    simpa [rowModel] using v
  have point (j : Nat) (hj : j∈others 13 a) :
      pairCount 13 a j p+atom b (pairCount 13 a b h) j =
      (pairCount 13 a j h+(if j=b then 0 else 7))+atom b (pairCount 13 a b p) j := by
    by_cases e : j=b
    · subst j; simp [atom,Nat.add_comm]
    · simp [atom,e,cross j hj e]
  have sum := sumEqual _ _ _ point
  rw [splitSum,splitSum,splitSum,atomSum,atomSum,L.2.1,L.2.2.1] at sum
  have geom := everyMem allThirteen (List.mem_range.mpr ha)
  have pp := pairsSum 13 a p geom
  have hh := pairsSum 13 a h geom
  unfold signedPoint at da
  unfold signedPair
  omega

theorem markedPair {p h : Nat → Bool} (B : Bounds p h) (a b : Nat)
    (ha : a<13) (hb : b<13) (ab : a≠b) (da : signedPoint 13 a p h=38)
    (db : signedPoint 13 b p h=38) : signedPair 13 a b p h = -1 :=
  secondary B a b ha hb ab da db

theorem negativePair {p h : Nat → Bool} (B : Bounds p h) :
    ∃ a b, a<13 ∧ b<13 ∧ a≠b ∧ signedPoint 13 a p h=38 ∧ signedPoint 13 b p h=38 ∧
      signedPair 13 a b p h = -1 := by
  obtain ⟨a,b,ha,hb,ab,da,db⟩ := twoExceptional B
  exact ⟨a,b,ha,hb,ab,da,db,markedPair B a b ha hb ab da db⟩

theorem uncoveredAtLightExceptional {p h : Nat → Bool} (B : Bounds p h) (a : Nat)
    (ha : a<13) (da : signedPoint 13 a p h=38) (light : pointCount 13 a h≤1) :
    ∃ b, b<13 ∧ a≠b ∧ pairCount 13 a b p=0 := by
  obtain ⟨b,hb,ba,db⟩ := secondExceptional B a ha
  have q := markedPair B a b ha hb (Ne.symm ba) da db
  exact ⟨b,hb,Ne.symm ba,emptyFromNegative 13 a b p h (by omega) light⟩

#print axioms allLedger
#print axioms markedPair
#print axioms negativePair
#print axioms uncoveredAtLightExceptional
end FleetHelpers.ArbitraryExceptionalPair
