prelude
import FleetHelpers.PhysicalEight
import FleetHelpers.FamilyIsomorphism
import FleetHelpers.MarkedLinkTransport
import Init.Data.List.Perm

namespace FleetHelpers.PhysicalEightFamily
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedAncestor
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.PhysicalEight
open FleetHelpers.MarkedLinkTransport
open FleetHelpers.FamilyIsomorphism
open FleetHelpers.MarkedRelabelling

private theorem filteredMap {α β : Type} (xs : List α) (p : α → Bool)
    (f : α → β) (q : β → Bool) (eq : ∀ x∈xs, p x = q (f x)) :
    (xs.filter p).map f = (xs.map f).filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have a := eq x (by simp)
    have b := ih (fun y hy => eq y (List.mem_cons_of_mem x hy))
    cases flag : q (f x) <;> simp [a, flag, b]

private theorem zeroIfNeg {m : Nat} {s : Bool} (h : (m != 0) = !s) : (m == 0) = s := by
  change (!(m == 0)) = !s at h
  have e := congrArg Bool.not h
  simpa using e

def coreEntries : List (Nat × Nat) := six.tripleMasks.zip (List.range 20)
def pairEntries : List (Nat × Nat) := six.pairMasks.zip (List.range 15)
def physicalPairs (side : Nat) (a : Nat × Nat) : Nat := (a.1 <<< 2) ||| side
def coreTriples (a : Nat × Nat) : Nat := a.1 <<< 2

private theorem coreRead (p : Nat → Bool) {e : Nat × Nat} (h : e∈coreEntries) :
    (((1 <<< e.2) &&& pickMask (coreBits p) (six.tripleData.map Prod.fst)) != 0) =
      p (coreTriples e) := by
  change e ∈ [(7, 0), (11, 1), (13, 2), (14, 3), (19, 4), (21, 5), (22, 6), (25, 7), (26, 8), (28, 9), (35, 10), (37, 11), (38, 12), (41, 13), (42, 14), (44, 15), (49, 16), (50, 17), (52, 18), (56, 19)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact bitSelection (p := coreBits p) (by decide) (by decide) (by decide)

private theorem sideRead1 (p : Nat → Bool) {e : Nat × Nat} (h : e∈pairEntries) :
    (((1 <<< e.2) &&& pickMask (omitBits 1 p) (powers 15)) == 0) = p (physicalPairs 1 e) := by
  change e ∈ [(3, 0), (5, 1), (6, 2), (9, 3), (10, 4), (12, 5), (17, 6), (18, 7), (20, 8), (24, 9), (33, 10), (34, 11), (36, 12), (40, 13), (48, 14)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact zeroIfNeg (bitSelection (p := omitBits 1 p) (by decide) (by decide) (by decide))

private theorem sideRead2 (p : Nat → Bool) {e : Nat × Nat} (h : e∈pairEntries) :
    (((1 <<< e.2) &&& pickMask (omitBits 2 p) (powers 15)) == 0) = p (physicalPairs 2 e) := by
  change e ∈ [(3, 0), (5, 1), (6, 2), (9, 3), (10, 4), (12, 5), (17, 6), (18, 7), (20, 8), (24, 9), (33, 10), (34, 11), (36, 12), (40, 13), (48, 14)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact zeroIfNeg (bitSelection (p := omitBits 2 p) (by decide) (by decide) (by decide))

def physicalScaffold : List Nat :=
  coreEntries.map coreTriples ++ pairEntries.map (physicalPairs 1) ++ pairEntries.map (physicalPairs 2)

theorem matchesScaffold : physicalScaffold.Perm
    ((FleetHelpers.MarkedCore.masks 8 3).filter (fun t => !onPair t)) := by decide +kernel

def fromPhysical (p : Nat → Bool) : List Nat :=
  assembled (pickMask (omitBits 1 p) (powers 15)) (pickMask (omitBits 2 p) (powers 15))
    (pickMask (coreBits p) (six.tripleData.map Prod.fst))

theorem scaffoldReads (p : Nat → Bool) : fromPhysical p = physicalScaffold.filter p := by
  have a := filteredMap coreEntries
    (fun e => ((1 <<< e.2) &&& pickMask (coreBits p) (six.tripleData.map Prod.fst)) != 0)
    coreTriples p (fun x hx => coreRead p hx)
  have b := filteredMap pairEntries
    (fun e => ((1 <<< e.2) &&& pickMask (omitBits 1 p) (powers 15)) == 0)
    (physicalPairs 1) p (fun x hx => sideRead1 p hx)
  have c := filteredMap pairEntries
    (fun e => ((1 <<< e.2) &&& pickMask (omitBits 2 p) (powers 15)) == 0)
    (physicalPairs 2) p (fun x hx => sideRead2 p hx)
  unfold physicalScaffold
  rw [List.filter_append, List.filter_append, ←a, ←b, ←c]
  unfold fromPhysical assembled
  simp only [List.map_map] <;> rfl

private theorem removeEmpty (p guard : Nat → Bool) (xs : List Nat)
    (empty : ∀ t∈xs, guard t = true → p t = false) :
    (xs.filter (fun t => !guard t)).filter p = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have k := ih (fun y hy => empty y (List.mem_cons_of_mem x hy))
    cases a : guard x with
    | false => simp [a, k]
    | true =>
      have b := empty x (by simp) a
      simp [a, b, k]

theorem physicalOrder (p : Nat → Bool) (noPair : Uncovered 8 p) :
    (fromPhysical p).Perm (selectedEdges 8 p) := by
  rw [scaffoldReads]
  have all := List.Perm.filter p matchesScaffold
  rw [removeEmpty p onPair (FleetHelpers.MarkedCore.masks 8 3) noPair] at all
  exact all

theorem underlyingPhysicalFamily (p : Nat → Bool) (safe : Ordinary 8 p)
    (noPair : Uncovered 8 p) (large : 34≤edgeCount 8 p) :
    ∃ (ix : Nat) (rho target : List Nat),
      eightParents[ix]? = some target ∧
      Isomorphism 8 (selectedEdges 8 p) target rho := by
  obtain ⟨ix,rho,target,one,verified⟩ := canonicalAssembly p safe noPair large
  have iso := checkedIsomorphism verified
  have perm := physicalOrder p noPair
  refine ⟨ix,rho,target,one,iso.1,?_,?_⟩
  · intro t ht
    exact iso.2.1 t (perm.mem_iff.mpr ht)
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := iso.2.2 t ht
    exact ⟨s,perm.mem_iff.mp hs,rfl⟩

#print axioms physicalOrder
#print axioms underlyingPhysicalFamily
end FleetHelpers.PhysicalEightFamily
