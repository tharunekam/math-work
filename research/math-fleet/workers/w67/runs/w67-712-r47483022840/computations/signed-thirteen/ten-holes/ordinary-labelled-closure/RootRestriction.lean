prelude
import FleetHelpers.MarkedDeletion
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range

namespace FleetHelpers.RootRestriction

open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion

def liftMask (v m : Nat) : Nat :=
  (m &&& ((1 <<< v)-1)) ||| ((m >>> v) <<< (v+1))

def withRoot (v m : Nat) : Nat := (1 <<< v) ||| liftMask v m
def missingRoot (v t : Nat) : Bool := (t &&& (1 <<< v)) == 0
def onPair (t : Nat) : Bool := (t &&& 3) == 3
def faces (n q : Nat) : List Nat := (masks n 3).filter (fun t => (q &&& t) == t)
def sides (n t : Nat) : List Nat := (masks n 2).filter (fun p => (t &&& p) == p)

def Ordinary (n : Nat) (chosen : Nat → Bool) : Prop :=
  ∀ q ∈ masks n 4, ∃ t ∈ faces n q, chosen t = false

def Uncovered (n : Nat) (chosen : Nat → Bool) : Prop :=
  ∀ t ∈ masks n 3, onPair t = true → chosen t = false

def restricted (v : Nat) (chosen : Nat → Bool) : Nat → Bool := fun t => chosen (liftMask v t)
def newLink (v : Nat) (chosen : Nat → Bool) : Nat → Bool := fun p => chosen (withRoot v p)

def noNewTetra (n : Nat) (old link : Nat → Bool) : Prop :=
  ∀ t ∈ masks n 3, old t = true → ∃ p ∈ sides n t, link p = false

def geometryCheck (n v : Nat) : Bool :=
  ((masks n 3).filter (missingRoot v) == (masks (n-1) 3).map (liftMask v)) &&
  ((masks n 3).filter (fun t => !missingRoot v t) == (masks (n-1) 2).map (withRoot v)) &&
  every (fun q => (masks n 4).contains (liftMask v q) &&
    (faces n (liftMask v q) == (faces (n-1) q).map (liftMask v))) (masks (n-1) 4) &&
  every (fun t => !onPair t || onPair (liftMask v t)) (masks (n-1) 3) &&
  every (fun t => (masks n 4).contains (withRoot v t) &&
    every (fun large => large == liftMask v t ||
      ((sides (n-1) t).map (withRoot v)).contains large) (faces n (withRoot v t))) (masks (n-1) 3) &&
  (masks n 3).contains (withRoot v 3) && onPair (withRoot v 3)

theorem sumMap {α β : Type} (f : β → Nat) (g : α → β) (xs : List α) :
    sumBy f (xs.map g) = sumBy (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumBy, ih]

private theorem sumKeep (chosen : Nat → Bool) (v : Nat) (ts : List Nat) :
    sumBy (survives chosen v) ts = sumBy (indicator chosen) (ts.filter (missingRoot v)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases e : missingRoot v t with
    | false =>
      have b : ((t &&& (1 <<< v)) == 0) = false := e
      simp [sumBy, survives, absence, e, b, ih]
    | true =>
      have b : ((t &&& (1 <<< v)) == 0) = true := e
      simp [sumBy, survives, absence, e, b, ih]

private theorem splitSum {α : Type} (f : α → Nat) (guard : α → Bool) (xs : List α) :
    sumBy f xs = sumBy f (xs.filter guard) + sumBy f (xs.filter (fun z => !guard z)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : guard x <;> simp [sumBy, e] <;> omega

structure RootFacts (n v : Nat) (chosen : Nat → Bool) : Prop where
  oldCount : edgeCount (n-1) (restricted v chosen) = deletion n chosen v
  decomposition : edgeCount n chosen = edgeCount (n-1) (restricted v chosen) +
    sumBy (indicator (newLink v chosen)) (masks (n-1) 2)
  ordinary : Ordinary n chosen → Ordinary (n-1) (restricted v chosen)
  pair : Uncovered n chosen → Uncovered (n-1) (restricted v chosen)
  forbiddenTriangles : Ordinary n chosen → noNewTetra (n-1) (restricted v chosen) (newLink v chosen)
  missingArc : Uncovered n chosen → newLink v chosen 3 = false

theorem extracted {n v : Nat} (chosen : Nat → Bool) (valid : geometryCheck n v = true) :
    RootFacts n v chosen := by
  simp only [geometryCheck, Bool.and_eq_true, and_assoc, beq_iff_eq] at valid
  obtain ⟨kept, dropped, baseQuads, basePair, withQuads, markedTriple, markedPair⟩ := valid
  constructor
  · unfold deletion edgeCount
    rw [sumKeep, kept, sumMap] <;> rfl
  · unfold edgeCount
    rw [splitSum (indicator chosen) (missingRoot v), kept, dropped, sumMap, sumMap] <;> rfl
  · intro safe q hq
    have recd := everyMem baseQuads hq
    have keep : liftMask v q ∈ masks n 4 ∧ faces n (liftMask v q) =
        (faces (n-1) q).map (liftMask v) := by simpa using recd
    obtain ⟨t,ht,missing⟩ := safe _ keep.1
    rw [keep.2] at ht
    obtain ⟨small,inSmall,rfl⟩ := List.mem_map.mp ht
    exact ⟨small,inSmall,missing⟩
  · intro oldUncovered t ht marked
    have mark := everyMem basePair ht
    have mt : onPair (liftMask v t) = true := by simpa [marked] using mark
    have oldMember : liftMask v t ∈ (masks n 3).filter (missingRoot v) := by
      rw [kept]
      exact List.mem_map.mpr ⟨t,ht,rfl⟩
    exact oldUncovered _ (List.mem_of_mem_filter oldMember) mt
  · intro safe t ht ord
    have recd := everyMem withQuads ht
    have use : withRoot v t ∈ masks n 4 ∧
        every (fun z => z == liftMask v t || ((sides (n-1) t).map (withRoot v)).contains z)
          (faces n (withRoot v t)) = true := by simpa using recd
    obtain ⟨big,hbig,no⟩ := safe _ use.1
    have q := everyMem use.2 hbig
    have either : big = liftMask v t ∨ big ∈ (sides (n-1) t).map (withRoot v) := by simpa using q
    rcases either with rfl | fromLink
    · change chosen (liftMask v t) = true at ord
      simp [ord] at no
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp fromLink
      exact ⟨p,hp,no⟩
  · intro noPair
    have member : withRoot v 3 ∈ masks n 3 := by simpa using markedTriple
    exact noPair _ member markedPair

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem allNine : every (geometryCheck 9) outside9 = true := by decide +kernel
theorem allTen : every (geometryCheck 10) outside10 = true := by decide +kernel

theorem nineExtraction (p : Nat → Bool) {v : Nat} (outside : v ∈ outside9) : RootFacts 9 v p :=
  extracted p (everyMem allNine outside)

theorem tenExtraction (p : Nat → Bool) {v : Nat} (outside : v ∈ outside10) : RootFacts 10 v p :=
  extracted p (everyMem allTen outside)

#print axioms extracted
#print axioms nineExtraction
#print axioms tenExtraction
end FleetHelpers.RootRestriction
