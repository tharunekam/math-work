module
public import CoreNormalized
public section
namespace E19Negative.Common07

def rows : List (List Nat) := [
  [131, 69, 74, 140, 400, 352, 592, 1184, 2240, 3840],
  [131, 2096, 74, 2054, 324, 392, 656, 1184, 2240, 3840],
  [133, 138, 262, 176, 1044, 552, 328, 592, 1120, 1920],
  [133, 146, 84, 328, 648, 2096, 608, 1184, 2240, 3840],
  [133, 386, 76, 2088, 336, 656, 608, 1184, 2240, 3840],
  [133, 386, 84, 2088, 328, 656, 608, 1184, 2240, 3840],
  [133, 386, 100, 2088, 584, 336, 656, 1184, 2240, 3840],
  [133, 578, 100, 2088, 336, 392, 656, 1184, 2240, 3840]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [131, 69, 74, 140, 400, 352, 592, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [131, 2096, 74, 2054, 324, 392, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [133, 138, 262, 176, 1044, 552, 328, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [133, 146, 84, 328, 648, 2096, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [133, 386, 76, 2088, 336, 656, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [133, 386, 84, 2088, 328, 656, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [133, 386, 100, 2088, 584, 336, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [133, 578, 100, 2088, 336, 392, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common07
