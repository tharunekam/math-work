import FleetHelpers.DirectedCensusAll

namespace FleetHelpers.DirectedCensusMetrics
open FleetHelpers.DirectedCensusData FleetHelpers.DirectedRowCensus
open FleetHelpers.DirectedCensusAll

def arcCount (z : List (Finset V)) : ℕ := (z.map Finset.card).sum

def forkCount (z : List (Finset V)) : ℕ := (z.map forks).sum

def metrics (s : Case) : Bool :=
  decide s.roster.Nodup && s.roster.all (fun z=>decide (arcCount z=57 ∧ forkCount z=98))

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem group00 : FleetHelpers.DirectedCensusGroup00.cases.all metrics=true := by decide +kernel
private theorem group01 : FleetHelpers.DirectedCensusGroup01.cases.all metrics=true := by decide +kernel
private theorem group02 : FleetHelpers.DirectedCensusGroup02.cases.all metrics=true := by decide +kernel
private theorem group03 : FleetHelpers.DirectedCensusGroup03.cases.all metrics=true := by decide +kernel
private theorem group04 : FleetHelpers.DirectedCensusGroup04.cases.all metrics=true := by decide +kernel
private theorem group05 : FleetHelpers.DirectedCensusGroup05.cases.all metrics=true := by decide +kernel
private theorem group06 : FleetHelpers.DirectedCensusGroup06.cases.all metrics=true := by decide +kernel
private theorem group07 : FleetHelpers.DirectedCensusGroup07.cases.all metrics=true := by decide +kernel
private theorem group08 : FleetHelpers.DirectedCensusGroup08.cases.all metrics=true := by decide +kernel
private theorem group09 : FleetHelpers.DirectedCensusGroup09.cases.all metrics=true := by decide +kernel
private theorem group10 : FleetHelpers.DirectedCensusGroup10.cases.all metrics=true := by decide +kernel


theorem all_metrics : cases.all metrics=true := by
  simp only [cases,List.all_append,group00,group01,group02,group03,group04,group05,
    group06,group07,group08,group09,group10]

theorem distinct_roster (s : Case) (hs : s∈cases) : s.roster.Nodup := by
  have yes := List.all_eq_true.mp all_metrics s hs
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1

theorem witness_counts (s : Case) (hs : s∈cases) (z : List (Finset V)) (hz : z∈s.roster) :
    arcCount z=57 ∧ forkCount z=98 := by
  have yes := List.all_eq_true.mp all_metrics s hs
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 z hz)

theorem assignments_at_threshold (s : Case) (hs : s∈cases) (r : V→Finset V)
    (asym : ∀ i j,j∈r i → i∉r j)
    (free : ∀ i j k,j∈r i → k∈r i → s.ordinary i j k=false)
    (enough : 97≤score s.order r) :
    (s.order.map fun i=>(r i).card).sum=57 ∧ score s.order r=98 := by
  simpa [arcCount,forkCount,score,List.map_map,Function.comp_def] using
    witness_counts s hs (s.order.map r) (all_orientations s hs r asym free enough)

end FleetHelpers.DirectedCensusMetrics
