module
public import CoreNormalized
public section
namespace E19Negative.Common09

def rows : List (List Nat) := [
  [145, 194, 164, 546, 276, 1048, 296, 592, 1120, 1920],
  [145, 386, 140, 84, 328, 2096, 608, 1184, 2240, 3840],
  [145, 386, 1044, 1096, 292, 648, 112, 1184, 2240, 3840],
  [145, 642, 1036, 52, 392, 1104, 608, 1184, 2240, 3840],
  [161, 138, 148, 290, 548, 1048, 328, 592, 1120, 1920],
  [161, 146, 276, 290, 196, 328, 552, 592, 1120, 1920],
  [162, 289, 137, 322, 148, 524, 280, 592, 1120, 1920],
  [193, 38, 74, 324, 1048, 168, 304, 592, 1120, 1920]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [145, 194, 164, 546, 276, 1048, 296, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [145, 386, 140, 84, 328, 2096, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [145, 386, 1044, 1096, 292, 648, 112, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [145, 642, 1036, 52, 392, 1104, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [161, 138, 148, 290, 548, 1048, 328, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [161, 146, 276, 290, 196, 328, 552, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [162, 289, 137, 322, 148, 524, 280, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [193, 38, 74, 324, 1048, 168, 304, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common09
