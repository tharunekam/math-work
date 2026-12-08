module
public import CoreNormalized
public section
namespace E19Negative.Common08

def rows : List (List Nat) := [
  [133, 1090, 44, 1044, 648, 400, 608, 1184, 2240, 3840],
  [137, 146, 546, 1036, 196, 304, 328, 592, 1120, 1920],
  [137, 148, 162, 273, 1034, 324, 552, 592, 1120, 1920],
  [137, 148, 1034, 194, 324, 552, 304, 592, 1120, 1920],
  [137, 194, 524, 324, 176, 296, 592, 1048, 1120, 1920],
  [137, 546, 388, 56, 584, 336, 656, 1184, 2240, 3840],
  [137, 642, 44, 1092, 1048, 400, 608, 1184, 2240, 3840],
  [137, 642, 148, 1036, 56, 1104, 608, 1184, 2240, 3840]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [133, 1090, 44, 1044, 648, 400, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [137, 146, 546, 1036, 196, 304, 328, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [137, 148, 162, 273, 1034, 324, 552, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [137, 148, 1034, 194, 324, 552, 304, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [137, 194, 524, 324, 176, 296, 592, 1048, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [137, 546, 388, 56, 584, 336, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [137, 642, 44, 1092, 1048, 400, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [137, 642, 148, 1036, 56, 1104, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common08
