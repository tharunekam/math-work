prelude
import FleetHelpers.SignedPairIncidence
import FleetHelpers.SevenPhysicalUpper

namespace FleetHelpers.FullMarkedPairTen
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.SignedPairRestriction
open FleetHelpers.SignedPairIncidence

def shift (x : Nat) := x <<< 2
def left (x : Nat) := shift x ||| 1
def right (x : Nat) := shift x ||| 2
def root (x : Nat) := shift x ||| 3
def old := (masks 8 3).map shift
def pairs := masks 8 2
def stars := (masks 8 1).map root

private theorem summationOrder {a b : List Nat} (f : Nat → Nat) (order : a.Perm b) :
    sumBy f a=sumBy f b := by
  induction order with
  | nil => rfl
  | cons x _ ih => simp [sumBy,ih]
  | swap _ _ _ => simp only [sumBy]; omega
  | trans _ _ i j => exact i.trans j

private theorem summationJoin (f : Nat → Nat) (a b : List Nat) :
    sumBy f (a++b)=sumBy f a+sumBy f b := by
  induction a with
  | nil => simp [sumBy]
  | cons a as ih => simp [sumBy,ih,Nat.add_assoc]

private theorem selectKeep (f : Nat → Bool) (test : Nat → Bool) (xs : List Nat) :
  sumBy (indicator (fun t => f t && test t)) xs=sumBy (indicator f) (xs.filter test) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases v:test x <;> cases u:f x <;> simp [indicator,sumBy,v,u,ih]

private theorem below (f g : Nat → Nat) (xs : List Nat) (rel : ∀ i∈xs,f i≤g i) :
    sumBy f xs≤sumBy g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (rel x (by simp)) (ih (fun j hj => rel j (List.mem_cons_of_mem x hj)))

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

theorem parts : (masks 10 3).Perm (old++(pairs.map left++(pairs.map right++stars))) := by decide +kernel

theorem starPart : (masks 10 3).filter (fun t => vertex 0 t && vertex 1 t)=stars := by decide +kernel

theorem oldCoordinates : every (fun q => (masks 10 4).contains (shift q) &&
    every (fun t => ((faces 8 q).map shift).contains t) (faces 10 (shift q))) (masks 8 4)=true := by decide +kernel

theorem mixedCoordinates : every (fun xy => (masks 10 4).contains (root xy) &&
    every (fun t => (t==left xy || t==right xy) || stars.contains t) (faces 10 (root xy))) pairs=true := by decide +kernel

theorem starSum (p : Nat → Bool) : pairCount 10 0 1 p=sumBy (indicator p) stars := by
  unfold pairCount edgeCount
  simp only [Bool.and_assoc]
  rw [selectKeep,starPart]

theorem everyStar (p : Nat → Bool) (full : pairCount 10 0 1 p=8) :
    ∀ t∈stars,p t=true := by
  have hi (i : Nat) (_hi : i∈stars) : indicator p i≤1 := by cases v:p i <;> simp [indicator,v]
  have eq : sumBy (indicator p) stars=sumBy (fun _ => 1) stars := by
    rw [←starSum,full,constantSum] <;> rfl
  intro t ht
  have unit := tightEntries _ _ _ hi eq ht
  cases v:p t <;> simp_all [indicator]

theorem onlyOne (p : Nat → Bool) (safe : Ordinary 10 p) (full : pairCount 10 0 1 p=8)
    (xy : Nat) (hxy : xy∈pairs) : indicator p (left xy)+indicator p (right xy)≤1 := by
  have c : root xy∈masks 10 4 ∧ every (fun t => (t==left xy || t==right xy) || stars.contains t)
      (faces 10 (root xy))=true := by simpa using everyMem mixedCoordinates hxy
  obtain ⟨t,ht,absent⟩ := safe _ c.1
  have shape : (t=left xy ∨ t=right xy) ∨ t∈stars := by simpa using everyMem c.2 ht
  rcases shape with (rfl|rfl)|star
  · cases v:p (right xy) <;> simp [indicator,absent,v]
  · cases v:p (left xy) <;> simp [indicator,absent,v]
  · have contradiction := everyStar p full t star
    simp [absent] at contradiction

theorem bound (p : Nat → Bool) (safe : Ordinary 10 p) (full : pairCount 10 0 1 p=8) :
    edgeCount 10 p≤72 := by
  have reduced : Ordinary 8 (fun t => p (shift t)) := by
    intro q hq
    have c : shift q∈masks 10 4 ∧ every (fun t => ((faces 8 q).map shift).contains t)
        (faces 10 (shift q))=true := by simpa using everyMem oldCoordinates hq
    obtain ⟨t,ht,absent⟩ := safe _ c.1
    have present : t∈(faces 8 q).map shift := by simpa using everyMem c.2 ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp present
    exact ⟨s,hs,absent⟩
  have oldCap := FleetHelpers.SevenPhysicalUpper.eight (fun t => p (shift t)) reduced
  have occupied := below (fun xy => indicator p (left xy)+indicator p (right xy)) (fun _ => 1) pairs
    (onlyOne p safe full)
  rw [splitSum,constantSum] at occupied
  have count := summationOrder (indicator p) parts
  simp only [summationJoin,old,sumMap] at count
  have base : sumBy (fun x => indicator p (shift x)) (masks 8 3)≤36 := oldCap
  have a : sumBy (indicator p) stars=8 := (starSum p).symm.trans full
  have pairLength : pairs.length=28 := by decide
  rw [pairLength] at occupied
  change sumBy (indicator p) (masks 10 3)≤72
  omega

#print axioms starSum
#print axioms everyStar
#print axioms onlyOne
#print axioms bound
end FleetHelpers.FullMarkedPairTen
