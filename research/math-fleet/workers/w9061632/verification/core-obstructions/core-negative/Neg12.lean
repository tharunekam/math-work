module
public import CoreNormalized
public section
namespace E19Negative.Common12

def rows : List (List Nat) := [
  [273, 290, 1044, 1064, 324, 392, 592, 672, 1216, 1792],
  [273, 322, 292, 392, 532, 584, 672, 1072, 2240, 3840],
  [273, 322, 388, 296, 648, 1104, 560, 1184, 2240, 3840],
  [289, 266, 137, 162, 1044, 580, 336, 536, 1120, 1920],
  [289, 274, 152, 194, 164, 324, 552, 592, 1120, 1920],
  [289, 322, 268, 400, 548, 584, 1104, 1184, 2240, 3840],
  [289, 322, 268, 548, 584, 2096, 1104, 1184, 2240, 3840],
  [289, 322, 268, 548, 656, 584, 1104, 1184, 2240, 3840]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [273, 290, 1044, 1064, 324, 392, 592, 672, 1216, 1792] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [273, 322, 292, 392, 532, 584, 672, 1072, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [273, 322, 388, 296, 648, 1104, 560, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [289, 266, 137, 162, 1044, 580, 336, 536, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [289, 274, 152, 194, 164, 324, 552, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [289, 322, 268, 400, 548, 584, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [289, 322, 268, 548, 584, 2096, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [289, 322, 268, 548, 656, 584, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common12
