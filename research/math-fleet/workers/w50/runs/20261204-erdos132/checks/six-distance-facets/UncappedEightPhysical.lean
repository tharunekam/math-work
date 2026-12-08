import UncappedPairBound
import SixPinChartEligibility
import Mathlib.Data.List.Perm.Basic

namespace Erdos132.SixPinMeasurements
open Finset
open Erdos132.SixPinClique (Bank)
open Erdos132.ScarceColourCover (spectrum)
open Erdos132.SixPinPairCensus (observed eligible)
open Erdos132.UncappedPairBound (spokes joined deleteZero special)

def pairFrame (a b : Fin 5) := pinEdges++spokeEdges a++spokeEdges b++[(newSite a,newSite b)]
def deleteFrame (a b : Fin 5) :=
  pinEdges.drop 5++(spokeEdges a).drop 1++(spokeEdges b).drop 1++[(newSite a,newSite b)]

set_option maxHeartbeats 0 in
theorem all_pair_frames : ∀a b : Fin 5,a<b →
    (pairFrame a b).Perm (eightEdges a b (List.range 8)) ∧
    (erasedSites a b 0).card=7 ∧ ∀i∈erasedSites a b 0,∀j∈erasedSites a b 0,
      i<j → (i,j)∈deleteFrame a b := by decide

theorem Chart.joined_labels {A} (q : Chart A) (bank : Bank) (fit : q.matches bank)
    (a b : Fin 5) :
    joined bank (q.starCode a) (q.starCode b) (q.label (newSite a) (newSite b)).val=q.hues (pairFrame a b) := by
  have app (l r : List (Fin 11 × Fin 11)) : q.hues (l++r)=q.hues l++q.hues r:=List.map_append
  have star (j : Fin 5) : spokes (q.starCode j)=q.hues (spokeEdges j):=q.spoke_labels j
  simp only [joined,pairFrame,q.pin_labels bank fit,star,app]
  all_goals rfl

theorem Chart.delete_labels {A} (q : Chart A) (bank : Bank) (fit : q.matches bank)
    (a b : Fin 5) :
    deleteZero bank (q.starCode a) (q.starCode b) (q.label (newSite a) (newSite b)).val=q.hues (deleteFrame a b) := by
  have app (l r : List (Fin 11 × Fin 11)) : q.hues (l++r)=q.hues l++q.hues r:=List.map_append
  have drop (l : List (Fin 11 × Fin 11)) (n : Nat) : q.hues (l.drop n)=(q.hues l).drop n:=List.map_drop
  have star (j : Fin 5) : spokes (q.starCode j)=q.hues (spokeEdges j):=q.spoke_labels j
  simp only [deleteZero,deleteFrame,q.pin_labels bank fit,star,app,drop]
  all_goals rfl

/-- Every observed eight-point extension uses the old signed pair bank,
or is exactly the newly admitted root-4 join. The ambient eleven-site set has
no assumed upper bound on pair multiplicity. -/
theorem Chart.uncapped_pair_eligible {A} (q : Chart A) (bank : Bank) (id : Nat)
    (fit : q.matches bank) (green : Erdos132.UncappedPairBound.checked bank id=true)
    (a b : Fin 5) (order : a<b) (asc : q.starCode a<q.starCode b)
    (ha : q.starCode a∈bank.stars) (hb : q.starCode b∈bank.stars)
    (allSeven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) :
    eligible bank (q.starCode a) (q.starCode b) (q.label (newSite a) (newSite b)).val=true ∨
    special id (q.starCode a) (q.starCode b) (q.label (newSite a) (newSite b)).val=true := by
  let c:=q.label (newSite a) (newSite b)
  by_cases exceptional : special id (q.starCode a) (q.starCode b) c.val=true
  · exact Or.inr exceptional
  apply Or.inl
  apply Bool.and_eq_true_iff.mpr
  obtain ⟨perm,nr,covers⟩:=all_pair_frames a b order
  constructor
  · apply List.all_eq_true.mpr
    intro h hg
    have outcome:=Erdos132.UncappedPairBound.local_alternative bank id green
      (q.starCode a) (q.starCode b) c.val h ha hb asc c.isLt (List.mem_range.mp hg) (by
        intro j small
        rw [q.delete_labels bank fit a b]
        exact q.all_hues allSeven _ _ nr covers ⟨j,small⟩)
    have bound:=outcome.resolve_right exceptional
    rw [q.joined_labels bank fit a b] at bound
    have same : (q.hues (pairFrame a b)).count h=(q.hues (eightEdges a b (List.range 8))).count h :=
      (perm.map (fun e=>(q.label e.1 e.2).val)).count_eq h
    rw [q.pair_labels bank fit a b (List.range 8) (fun _ m=>List.mem_range.mp m)]
    exact decide_eq_true (same ▸ bound)
  · apply List.all_eq_true.mpr
    intro removed hremoved
    rw [q.pair_labels bank fit a b ((List.range 8).erase removed)
      (fun _ h=>List.mem_range.mp (List.mem_of_mem_erase h))]
    apply List.all_eq_true.mpr
    intro h hh
    let m : Fin 8:=⟨removed,List.mem_range.mp hremoved⟩
    obtain ⟨size,all⟩:=erased_complete a b order m
    exact List.contains_iff_mem.mpr (q.all_hues allSeven _ _ size all ⟨h,List.mem_range.mp hh⟩)
end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.all_pair_frames
#print axioms Erdos132.SixPinMeasurements.Chart.uncapped_pair_eligible
