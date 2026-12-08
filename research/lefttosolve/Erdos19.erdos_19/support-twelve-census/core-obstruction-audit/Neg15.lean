module
public import CoreNormalized
public section
namespace E19Negative.Common15

def rows : List (List Nat) := [
  [515, 261, 266, 524, 400, 608, 1104, 1184, 2240, 3840],
  [517, 322, 584, 292, 1044, 392, 656, 1184, 2240, 3840],
  [521, 273, 1034, 1044, 546, 324, 296, 592, 1120, 1920],
  [521, 546, 145, 322, 140, 292, 592, 1048, 1120, 1920],
  [521, 578, 140, 548, 56, 1104, 656, 1184, 2240, 3840],
  [529, 578, 548, 648, 1044, 1096, 1184, 2096, 2240, 3840],
  [545, 321, 290, 524, 138, 148, 280, 592, 1120, 1920],
  [545, 578, 388, 304, 328, 648, 1104, 1184, 2240, 3840]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [515, 261, 266, 524, 400, 608, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [517, 322, 584, 292, 1044, 392, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [521, 273, 1034, 1044, 546, 324, 296, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [521, 546, 145, 322, 140, 292, 592, 1048, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [521, 578, 140, 548, 56, 1104, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [529, 578, 548, 648, 1044, 1096, 1184, 2096, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [545, 321, 290, 524, 138, 148, 280, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [545, 578, 388, 304, 328, 648, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common15
