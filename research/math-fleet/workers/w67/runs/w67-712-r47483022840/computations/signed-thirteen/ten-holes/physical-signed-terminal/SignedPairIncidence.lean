prelude
import FleetHelpers.SignedPairRestriction

namespace FleetHelpers.SignedPairIncidence
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.SignedPairRestriction

def withoutTwo (n i j : Nat) (p : Nat → Bool) :=
  edgeCount n (fun t => p t && !vertex i t && !vertex j t)
def signedTwo (n i j : Nat) (p h : Nat → Bool) : Int :=
  (withoutTwo n i j p:Int)-(withoutTwo n i j h:Int)

theorem splitSum {α : Type} (xs : List α) (f g : α → Nat) :
    sumBy (fun x => f x+g x) xs=sumBy f xs+sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumBy,ih]; omega

theorem sumZero {α : Type} (xs : List α) : sumBy (fun _ => 0) xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumBy,ih]

theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumBy (fun x => sumBy (f x) ys) xs=sumBy (fun y => sumBy (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (sumZero ys).symm
  | cons x xs ih =>
    simp only [sumBy]
    rw [splitSum,ih]

theorem constantSum {α : Type} (xs : List α) (v : Nat) :
    sumBy (fun _ => v) xs=xs.length*v := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp [sumBy,ih,Nat.succ_mul,Nat.add_comm]

theorem massSplit (n i j : Nat) (p : Nat → Bool) :
    withoutTwo n i j p + (pointCount n i p + pointCount n j p)=edgeCount n p+pairCount n i j p := by
  unfold withoutTwo pointCount pairCount edgeCount
  rw [←splitSum,←splitSum,←splitSum]
  apply sumEqual
  intro t ht
  cases a : p t <;> cases b : vertex i t <;> cases c : vertex j t <;> simp [indicator,a,b,c]

theorem physicalInclusionExclusion (n i j : Nat) (p h : Nat → Bool) :
    signedTwo n i j p h + signedPoint n i p h + signedPoint n j p h =
      signedSize n p h + signedPair n i j p h := by
  have x := massSplit n i j p
  have y := massSplit n i j h
  unfold signedTwo signedSize signedPoint signedPair
  omega

def others (n i : Nat) := (List.range n).filter (fun j => j != i)
def checkedIncidence (n i : Nat) : Bool :=
  every (fun t => (sumBy (fun j => indicator (vertex j) t) (others n i)) ==
    (if vertex i t then 2 else 3)) (masks n 3)

theorem pairsSum (n i : Nat) (p : Nat → Bool) (geom : checkedIncidence n i=true) :
    sumBy (fun j => pairCount n i j p) (others n i) = 2*pointCount n i p := by
  unfold pairCount pointCount edgeCount
  rw [exchange]
  have double (xs : List Nat) (f : Nat → Nat) : 2*sumBy f xs=sumBy (fun t => f t+f t) xs := by
    rw [splitSum]; omega
  rw [double]
  apply sumEqual
  intro t ht
  have shape : sumBy (fun j => indicator (vertex j) t) (others n i)=if vertex i t then 2 else 3 := by
    simpa using everyMem geom ht
  cases e : p t <;> cases b : vertex i t
  · simpa [indicator,e,b,sumZero]
  · simpa [indicator,e,b,sumZero]
  · simpa [indicator,e,b,sumZero]
  · have point : ∀ j∈others n i, indicator (fun t => p t && vertex i t && vertex j t) t=indicator (vertex j) t := by
      intro j hj
      simp [indicator,e,b]
    rw [sumEqual _ _ _ point,shape]
    simp [indicator,e,b]

theorem swapPair (n i j : Nat) (p : Nat → Bool) : pairCount n i j p=pairCount n j i p := by
  unfold pairCount edgeCount
  apply sumEqual
  intro t _
  cases a:p t <;> cases b:vertex i t <;> cases c:vertex j t <;> simp [indicator,a,b,c]

private theorem ordered (xs : List Nat) (f g : Nat → Nat) (cap : ∀ i∈xs,f i≤g i) : sumBy f xs≤sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have first := cap y (by simp)
    have tail := ih (fun z hz => cap z (List.mem_cons_of_mem y hz))
    simp only [sumBy]; omega

theorem tightEntries (xs : List Nat) (f g : Nat → Nat) (upper : ∀ i∈xs,f i≤g i)
    (same : sumBy f xs=sumBy g xs) {i : Nat} (inside : i∈xs) : f i=g i := by
  induction xs with
  | nil => cases inside
  | cons x xs ih =>
    have first := upper x (by simp)
    have cap : ∀ j∈xs,f j≤g j := fun j hj => upper j (List.mem_cons_of_mem x hj)
    have sums := ordered xs f g cap
    change f x+sumBy f xs=g x+sumBy g xs at same
    rcases List.mem_cons.mp inside with eq | rest
    · subst i; omega
    · exact ih cap (by omega) rest

set_option maxHeartbeats 120000000
set_option maxRecDepth 60000

theorem allThirteen : every (checkedIncidence 13) (List.range 13)=true := by decide +kernel

#print axioms massSplit
#print axioms physicalInclusionExclusion
#print axioms pairsSum
#print axioms swapPair
#print axioms tightEntries
#print axioms allThirteen
end FleetHelpers.SignedPairIncidence
