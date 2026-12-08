module
public import CoreNormalized
public section
namespace E19Negative.Common11

def rows : List (List Nat) := [
  [259, 161, 292, 146, 522, 196, 328, 592, 1120, 1920],
  [259, 304, 74, 134, 324, 392, 656, 1184, 2240, 3840],
  [261, 97, 70, 88, 522, 146, 164, 296, 560, 960],
  [261, 322, 296, 400, 548, 584, 1104, 1184, 2240, 3840],
  [261, 386, 296, 336, 548, 584, 656, 1184, 2240, 3840],
  [265, 145, 522, 532, 290, 196, 168, 336, 608, 896],
  [265, 322, 388, 304, 1096, 656, 608, 1184, 2240, 3840],
  [265, 386, 580, 336, 552, 1036, 656, 1184, 2240, 3840]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [259, 161, 292, 146, 522, 196, 328, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [259, 304, 74, 134, 324, 392, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [261, 97, 70, 88, 522, 146, 164, 296, 560, 960] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [261, 322, 296, 400, 548, 584, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [261, 386, 296, 336, 548, 584, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [265, 145, 522, 532, 290, 196, 168, 336, 608, 896] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [265, 322, 388, 304, 1096, 656, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [265, 386, 580, 336, 552, 1036, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common11
