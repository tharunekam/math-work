module
public import CoreNormalized
public section
namespace E19Negative.Common13

def rows : List (List Nat) := [
  [289, 322, 280, 388, 2084, 1096, 592, 1184, 2240, 3840],
  [289, 322, 548, 392, 1096, 2096, 592, 1184, 2240, 3840],
  [289, 322, 580, 552, 392, 656, 1104, 1184, 2240, 3840],
  [289, 386, 268, 336, 548, 584, 656, 1184, 2240, 3840],
  [289, 546, 580, 388, 328, 656, 2088, 1072, 2240, 3840],
  [321, 74, 134, 100, 2096, 392, 656, 1184, 2240, 3840],
  [321, 134, 74, 84, 392, 656, 608, 1184, 2240, 3840],
  [321, 386, 140, 84, 104, 2096, 656, 1184, 2240, 3840]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [289, 322, 280, 388, 2084, 1096, 592, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [289, 322, 548, 392, 1096, 2096, 592, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [289, 322, 580, 552, 392, 656, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [289, 386, 268, 336, 548, 584, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [289, 546, 580, 388, 328, 656, 2088, 1072, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [321, 74, 134, 100, 2096, 392, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [321, 134, 74, 84, 392, 656, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [321, 386, 140, 84, 104, 2096, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel


theorem rejected : rows.all (fun r => !(E19Obstruction.normalized r (fun _ : Fin 5 => 0))) = true := by
  simp [rows,item0,item1,item2,item3,item4,item5,item6,item7]

theorem five_colors_impossible (r : List Nat) (hr : r ∈ rows) :
    ¬ ∃ c : Nat → Fin 5, r.Pairwise fun a b => c a = c b → a &&& b = 0 := by
  apply E19Obstruction.normalized_impossible r 5
  have h := List.all_eq_true.mp rejected r hr
  simpa using h

#print axioms rejected
#print axioms five_colors_impossible
end E19Negative.Common13
