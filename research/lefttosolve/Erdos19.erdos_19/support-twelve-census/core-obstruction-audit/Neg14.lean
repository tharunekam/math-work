module
public import CoreNormalized
public section
namespace E19Negative.Common14

def rows : List (List Nat) := [
  [321, 386, 140, 84, 1096, 656, 608, 1184, 2240, 3840],
  [321, 386, 268, 304, 580, 648, 1104, 1184, 2240, 3840],
  [321, 386, 268, 304, 580, 1096, 656, 1184, 2240, 3840],
  [321, 578, 388, 296, 560, 648, 1104, 1184, 2240, 3840],
  [385, 74, 84, 134, 2088, 656, 608, 1184, 2240, 3840],
  [385, 74, 134, 100, 2088, 336, 656, 1184, 2240, 3840],
  [385, 518, 266, 276, 608, 1096, 656, 1184, 2240, 3840],
  [385, 1090, 268, 532, 648, 336, 608, 1184, 2240, 3840]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [321, 386, 140, 84, 1096, 656, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [321, 386, 268, 304, 580, 648, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [321, 386, 268, 304, 580, 1096, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [321, 578, 388, 296, 560, 648, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [385, 74, 84, 134, 2088, 656, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [385, 74, 134, 100, 2088, 336, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [385, 518, 266, 276, 608, 1096, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [385, 1090, 268, 532, 648, 336, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common14
