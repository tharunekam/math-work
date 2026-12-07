prelude
import FleetHelpers.OrdinaryPairCoverTen
namespace FleetHelpers.SignedPairRestriction
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.OrdinaryPairCoverTen

def vertex (i t : Nat) : Bool := (t &&& (1 <<< i)) != 0
def pointCount (n i : Nat) (p : Nat → Bool) := edgeCount n (fun t => p t && vertex i t)
def pairCount (n i j : Nat) (p : Nat → Bool) := edgeCount n (fun t => p t && vertex i t && vertex j t)
def signedSize (n : Nat) (p h : Nat → Bool) : Int := (edgeCount n p:Int)-(edgeCount n h:Int)
def signedPoint (n i : Nat) (p h : Nat → Bool) : Int := (pointCount n i p:Int)-(pointCount n i h:Int)
def signedPair (n i j : Nat) (p h : Nat → Bool) : Int := (pairCount n i j p:Int)-(pairCount n i j h:Int)

private theorem sumMonotone {α : Type} (xs : List α) (a b : α → Nat)
    (pointwise : ∀ x∈xs, a x≤b x) : sumBy a xs≤sumBy b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have k := pointwise x (by simp)
    have rest := ih (fun y hy => pointwise y (List.mem_cons_of_mem x hy))
    simp only [sumBy]; omega

theorem pairBelowPoint (n a b : Nat) (p : Nat → Bool) : pairCount n a b p≤pointCount n a p := by
  apply sumMonotone
  intro t _ht
  cases u:p t <;> cases v:vertex a t <;> cases w:vertex b t <;> simp [indicator,u,v,w]

theorem emptyFromNegative (n i j : Nat) (p h : Nat → Bool) (negative : signedPair n i j p h<0)
    (one : pointCount n i h≤1) : pairCount n i j p=0 := by
  have b := pairBelowPoint n i j h
  unfold signedPair at negative
  omega

private theorem eachZero (f : Nat → Nat) (xs : List Nat) (zero : sumBy f xs=0)
    {t : Nat} (inside : t∈xs) : f t=0 := by
  induction xs with
  | nil => cases inside
  | cons x xs ih =>
    change f x+sumBy f xs=0 at zero
    rcases List.mem_cons.mp inside with h | tail
    · subst t; omega
    · exact ih (by omega) tail

theorem zeroPairIsMissing (n : Nat) (p : Nat → Bool)
    (geometry : every (fun t => onPair t == (vertex 0 t && vertex 1 t)) (masks n 3)=true)
    (empty : pairCount n 0 1 p=0) : Uncovered n p := by
  intro t ht through
  have eq : onPair t=(vertex 0 t && vertex 1 t) := by simpa using everyMem geometry ht
  have both : vertex 0 t=true ∧ vertex 1 t=true := by
    rw [eq] at through
    exact Bool.and_eq_true.mp through
  have zero := eachZero (indicator (fun s => p s && vertex 0 s && vertex 1 s)) (masks n 3) empty ht
  cases e:p t with
  | false => rfl
  | true => simp [indicator,e,both.1,both.2] at zero

set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
theorem geometry13 : every (fun t => onPair t==(vertex 0 t && vertex 1 t)) (masks 13 3)=true := by decide +kernel

def firstTen : Bool :=
  every (fun t => (masks 13 3).contains t) (masks 10 3) &&
  every (fun q => (masks 13 4).contains q && (faces 13 q==faces 10 q)) (masks 10 4)
theorem firstTenChecked : firstTen=true := by decide +kernel

theorem restrictOrdinary {p : Nat → Bool} (safe : Ordinary 13 p) : Ordinary 10 p := by
  have d : every (fun t => (masks 13 3).contains t) (masks 10 3)=true ∧
    every (fun q => (masks 13 4).contains q && (faces 13 q==faces 10 q)) (masks 10 4)=true := by
    simpa [firstTen] using firstTenChecked
  intro q hq
  have c : q∈masks 13 4 ∧ faces 13 q=faces 10 q := by simpa using everyMem d.2 hq
  simpa [c.2] using safe q c.1

theorem restrictUncovered {p : Nat → Bool} (missing : Uncovered 13 p) : Uncovered 10 p := by
  have d : every (fun t => (masks 13 3).contains t) (masks 10 3)=true ∧
    every (fun q => (masks 13 4).contains q && (faces 13 q==faces 10 q)) (masks 10 4)=true := by
    simpa [firstTen] using firstTenChecked
  intro t ht mark
  exact missing t (by simpa using everyMem d.1 ht) mark

theorem negativePairRestriction (p h : Nat → Bool) (safe : Ordinary 13 p)
    (negative : signedPair 13 0 1 p h<0) (one : pointCount 13 0 h≤1) :
    edgeCount 10 p≤72 := by
  have missing := zeroPairIsMissing 13 p geometry13 (emptyFromNegative 13 0 1 p h negative one)
  exact uncoveredCap p (restrictOrdinary safe) (restrictUncovered missing)

theorem tenHoleTerminal (p h : Nat → Bool) (safe : Ordinary 13 p)
    (negative : signedPair 13 0 1 p h<0) (one : pointCount 13 0 h≤1)
    (localScore : 69≤signedSize 10 p h) (retained : 4≤edgeCount 10 h) : False := by
  have cap := negativePairRestriction p h safe negative one
  unfold signedSize at localScore
  omega

#print axioms pairBelowPoint
#print axioms emptyFromNegative
#print axioms zeroPairIsMissing
#print axioms restrictOrdinary
#print axioms restrictUncovered
#print axioms negativePairRestriction
#print axioms tenHoleTerminal
end FleetHelpers.SignedPairRestriction
