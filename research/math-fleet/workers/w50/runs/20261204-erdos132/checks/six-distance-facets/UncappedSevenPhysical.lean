import UncappedStarGeometry
import UncappedPairBound
import SixPinChartEligibility

namespace Erdos132.SixPinMeasurements
open Finset
open Erdos132.SixPinClique (Bank)
open Erdos132.SixPinRules (SingleBank)
open Erdos132.ScarceColourCover (spectrum)
open Erdos132.UncappedStarBound (Witness edge coversFive)
open Erdos132.UncappedPairBound (spokes)

theorem single_slot : ∀a : Fin 5,∀i j : Fin 7,i<j →
    (if j.val=6 then (spokeEdges a)[i.val]? else pinEdges[i.val*(11-i.val)/2+j.val-i.val-1]?)=
      some (place7 a i,place7 a j) := by decide

theorem Chart.read_uncapped_edge {A} (q : Chart A) (b : Bank) (fit : q.matches b)
    (a : Fin 5) (i j : Fin 7) (ne : i≠j) :
    edge b.base (spokes (q.starCode a)) i.val j.val=(q.label (place7 a i) (place7 a j)).val := by
  have increasing (x y : Fin 7) (lt : x<y) :
      edge b.base (spokes (q.starCode a)) x.val y.val=(q.label (place7 a x) (place7 a y)).val := by
    have p:=single_slot a x y lt
    have star : spokes (q.starCode a)=q.hues (spokeEdges a):=q.spoke_labels a
    have le : x.val≤y.val:=Nat.le_of_lt lt
    rw [edge,Nat.min_eq_left le,Nat.max_eq_right le,q.pin_labels b fit,star]
    by_cases last : y.val=6
    · rw [if_pos last] at p ⊢
      simp only [Chart.hues,List.getElem?_map,p,Option.map_some,Option.getD_some]
    · rw [if_neg last] at p ⊢
      simp only [Chart.hues,List.getElem?_map,p,Option.map_some,Option.getD_some]
  rcases lt_or_gt_of_ne ne with h|h
  · exact increasing i j h
  · have sym : edge b.base (spokes (q.starCode a)) i.val j.val=
        edge b.base (spokes (q.starCode a)) j.val i.val := by
      simp only [edge,Nat.min_comm i.val j.val,Nat.max_comm i.val j.val]
    exact sym.trans ((increasing j i h).trans (congrArg Fin.val (q.symmetric _ _)))

/-- The checked first-star bounds apply to the actual seven ordered sites
without any global frequency cap. -/
theorem Chart.uncapped_single_eligible {A} (q : Chart A) (b : Bank) (fit : q.matches b)
    (single : SingleBank) (same : single.baseHues=b.base) (a : Fin 5) (W : List Witness)
    (green : Erdos132.UncappedStarBound.checked b.base W=true)
    (allSeven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) :
    single.eligible (q.starCode a)=true := by
  let rays:=spokes (q.starCode a)
  have star : rays=q.hues (spokeEdges a):=q.spoke_labels a
  have word : b.base++rays=q.hues (sevenEdges a) := by
    rw [q.pin_labels b fit,star]
    exact List.map_append.symm
  obtain ⟨size,covers⟩:=single_complete a
  have each (c : Nat) (hc : c<5) : c∈b.base++rays := by
    rw [word]
    exact q.all_hues allSeven _ _ size covers ⟨c,hc⟩
  have all : coversFive b.base rays=true :=
    List.all_eq_true.mpr (fun c hc=>List.contains_iff_mem.mpr (each c (List.mem_range.mp hc)))
  let atSite:=fun t=>place7 a (Fin.ofNat 7 t)
  have wrap (i : Nat) (hi : i<7) : (Fin.ofNat 7 i).val=i:=Nat.mod_eq_of_lt hi
  have distinct (i : Nat) (hi : i<7) (j : Nat) (hj : j<7) (apart : i≠j) :
      atSite i≠atSite j := by
    intro eq
    have back:=congrArg Fin.val (place7_injective a eq)
    exact apart ((wrap i hi).symm.trans (back.trans (wrap j hj)))
  have measured (i : Nat) (hi : i<7) (j : Nat) (hj : j<7) (apart : i≠j) :
      dist (q.site (atSite i)) (q.site (atSite j))=
        q.value (Fin.ofNat 5 (edge b.base rays i j)) := by
    let u:=Fin.ofNat 7 i
    let v:=Fin.ofNat 7 j
    have uv : u≠v:=fun eq=>distinct i hi j hj apart (congrArg (place7 a) eq)
    have code : edge b.base rays i j=(q.label (atSite i) (atSite j)).val := by
      have read:=q.read_uncapped_edge b fit a u v uv
      change edge b.base rays (Fin.ofNat 7 i).val (Fin.ofNat 7 j).val=_ at read
      rwa [wrap i hi,wrap j hj] at read
    rw [q.measured _ _ (distinct i hi j hj apart),code]
    apply congrArg q.value
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (q.label (atSite i) (atSite j)).isLt).symm
  unfold SingleBank.eligible
  rw [same]
  apply List.all_eq_true.mpr
  intro c hc
  have small:=List.mem_range.mp hc
  apply decide_eq_true
  refine ⟨List.count_pos_iff.mpr (each c small),?_⟩
  exact Erdos132.UncappedStarBound.measured_cap green (by simp [rays,spokes]) (by
      intro d member
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp member
      exact Nat.mod_lt _ (by decide)) all
    (fun i=>q.site (atSite i)) (fun d=>q.value (Fin.ofNat 5 d))
    (fun i hi j hj ne=>q.site.injective.ne (distinct i hi j hj ne)) measured c small
end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.single_slot
#print axioms Erdos132.SixPinMeasurements.Chart.uncapped_single_eligible
