prelude
import FleetHelpers.FamilyIsomorphism
import FleetHelpers.RootRestriction
import FleetHelpers.MarkedAncestor

namespace FleetHelpers.MarkedLinkTransport

open FleetHelpers.MarkedCore
open FleetHelpers.MarkedRelabelling
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.FamilyIsomorphism

def inverse (rho : List Nat) : List Nat :=
  (List.range rho.length).map (fun v => rho.findIdx (fun j => j == v))

def carried (rho : List Nat) (link : Nat → Bool) : Nat → Bool :=
  fun q => link (moved (inverse rho) q)

def selectedEdges (n : Nat) (p : Nat → Bool) : List Nat := (FleetHelpers.MarkedCore.masks n 3).filter p

def validateTransport (n : Nat) (rho : List Nat) : Bool :=
  let pairs := FleetHelpers.MarkedCore.masks n 2
  let images := pairs.map (moved rho)
  every (fun q => images.contains q) pairs &&
  every (fun p => moved (inverse rho) (moved rho p) == p) pairs &&
  moved (inverse rho) 3 == 3 &&
  every (fun t => every (fun p => (sides n (moved rho t)).contains (moved rho p))
    (sides n t)) (FleetHelpers.MarkedCore.masks n 3)

private theorem permSum {α : Type} {a b : List α} (f : α → Nat) (h : a.Perm b) :
    sumBy f a = sumBy f b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumBy, ih]
  | swap _ _ _ => simp only [sumBy]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

structure LinkImage (n : Nat) (rho : List Nat) (target : List Nat)
    (link : Nat → Bool) : Prop where
  count : sumBy (indicator (carried rho link)) (FleetHelpers.MarkedCore.masks n 2) =
    sumBy (indicator link) (FleetHelpers.MarkedCore.masks n 2)
  mark : link 3 = false → carried rho link 3 = false
  avoids : ∀ t ∈ target, ∃ p ∈ sides n t, carried rho link p = false

theorem transportLink {n : Nat} {old link : Nat → Bool} {target rho : List Nat}
    (pairDistinct : (FleetHelpers.MarkedCore.masks n 2).Nodup)
    (isos : matchesFamily n (selectedEdges n old) target rho = true)
    (geometry : validateTransport n rho = true)
    (safe : noNewTetra n old link) : LinkImage n rho target link := by
  have iso := checkedIsomorphism isos
  have ready : every (fun q => ((FleetHelpers.MarkedCore.masks n 2).map (moved rho)).contains q) (FleetHelpers.MarkedCore.masks n 2) = true ∧
      every (fun p => moved (inverse rho) (moved rho p) == p) (FleetHelpers.MarkedCore.masks n 2) = true ∧
      moved (inverse rho) 3 = 3 ∧
      every (fun t => every (fun p => (sides n (moved rho t)).contains (moved rho p)) (sides n t))
        (FleetHelpers.MarkedCore.masks n 3) = true := by simpa [validateTransport, and_assoc] using geometry
  obtain ⟨allImages,leftInv,fixes,incidence⟩ := ready
  have bij : (FleetHelpers.MarkedCore.masks n 2).Perm ((FleetHelpers.MarkedCore.masks n 2).map (moved rho)) := by
    apply permOfNodupCover pairDistinct
    · intro p hp
      simpa using everyMem allImages hp
    · simp
  constructor
  · calc
      sumBy (indicator (carried rho link)) (FleetHelpers.MarkedCore.masks n 2) =
        sumBy (indicator (carried rho link)) ((FleetHelpers.MarkedCore.masks n 2).map (moved rho)) := permSum _ bij
      _ = sumBy (fun p => indicator (carried rho link) (moved rho p)) (FleetHelpers.MarkedCore.masks n 2) := sumMap _ _ _
      _ = sumBy (indicator link) (FleetHelpers.MarkedCore.masks n 2) := by
        apply sumEqual
        intro p hp
        have fixed : moved (inverse rho) (moved rho p) = p := by simpa using everyMem leftInv hp
        simp [indicator, carried, fixed]
  · intro h
    simpa [carried, fixes] using h
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := iso.2.2 t ht
    have selected : s ∈ FleetHelpers.MarkedCore.masks n 3 ∧ old s = true := by simpa [selectedEdges] using hs
    obtain ⟨p,hp,forbid⟩ := safe s selected.1 selected.2
    have half := everyMem incidence selected.1
    have keep : moved rho p ∈ sides n (moved rho s) := by simpa using everyMem half hp
    have inAll : p ∈ FleetHelpers.MarkedCore.masks n 2 := List.mem_of_mem_filter hp
    have back : moved (inverse rho) (moved rho p) = p := by simpa using everyMem leftInv inAll
    exact ⟨moved rho p, keep, by simpa [carried, back] using forbid⟩

def validEightMap (w : Witness) : Bool :=
  match FleetHelpers.MarkedAncestor.fullMap w with
  | none => false
  | some (_,rho) => validateTransport 8 rho

set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

theorem eightTransportMaps : every validEightMap sixWitnesses = true := by decide +kernel
theorem nineTransportMaps : every (fun r => validateTransport 9 r.2.2.2) eightToNine = true :=
  by decide +kernel

#print axioms transportLink
#print axioms eightTransportMaps
#print axioms nineTransportMaps
end FleetHelpers.MarkedLinkTransport
