import UncappedElevenClique
import UncappedElevenFrequency
import SixPinChartEligibility

namespace Erdos132.SixPinMeasurements
open Finset Erdos132.SixPinClique Erdos132.UncappedEleven
open OMA.S_erdos_132 (rareDistances)

/-- Reading the same chart on natural-number labels preserves exact counts. -/
theorem Chart.full_count_val {A} (q : Chart A) (c : Fin 5) :
    (q.hues allEdges).count c.val=q.fullHues.count c := by
  have mapped : q.hues allEdges=q.fullHues.map Fin.val := by
    simp only [Chart.hues,Chart.fullHues,List.map_map,Function.comp_def]
  rw [mapped,List.count_eq_countP,List.countP_map,List.count_eq_countP]
  apply List.countP_congr
  intro v _
  change (v.val==c.val)=true ↔ (v==c)=true
  simp only [beq_iff_eq,Fin.val_inj]

/-- The uncapped finite observer theorem now returns the canonical Erdős conclusion
at eleven sites once the physically observed state is registered. -/
theorem Chart.rare_of_reached {A} (q : Chart A) (size : A.card=11)
    (b : Bank) (p : State) (actual : Reachable b 5 p)
    (green : Erdos132.UncappedEleven.checked b=true) (readout : distances b p=q.hues allEdges) :
    2≤(rareDistances A).card := by
  classical
  have enough:=two_reached b green p actual
  have unique : (rareHues b p).Nodup := List.nodup_range.filter _
  have large : 1<(rareHues b p).toFinset.card := by
    rw [List.toFinset_card_of_nodup unique]
    exact enough
  obtain ⟨a,ha,c,hc,ne⟩:=one_lt_card.mp large
  have resolve {i : Nat} (hi : i∈(rareHues b p).toFinset) :
      ∃z : Fin 5,z.val=i ∧ 0<q.fullHues.count z ∧ q.fullHues.count z≤11 := by
    obtain ⟨small,okay⟩:=List.mem_filter.mp (List.mem_toFinset.mp hi)
    let z : Fin 5:=⟨i,List.mem_range.mp small⟩
    have pair : 0<(distances b p).count i ∧ (distances b p).count i≤11 := of_decide_eq_true okay
    rw [readout] at pair
    have same : (q.hues allEdges).count i=q.fullHues.count z:=q.full_count_val z
    exact ⟨z,rfl,same ▸ pair⟩
  obtain ⟨u,hu,pu,fu⟩:=resolve ha
  obtain ⟨v,hv,pv,fv⟩:=resolve hc
  exact q.two_rare_of_counts size (fun eq=>ne (hu.symm.trans ((congrArg Fin.val eq).trans hv))) pu fu pv fv
end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.Chart.rare_of_reached
