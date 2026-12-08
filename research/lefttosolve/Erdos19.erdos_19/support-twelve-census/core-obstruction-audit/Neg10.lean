module
public import CoreNormalized
public section
namespace E19Negative.Common10

def rows : List (List Nat) := [
  [193, 50, 74, 164, 324, 1048, 296, 592, 1120, 1920],
  [193, 70, 274, 28, 292, 168, 328, 592, 1120, 1920],
  [193, 134, 266, 324, 152, 304, 552, 592, 1120, 1920],
  [193, 138, 290, 148, 324, 280, 552, 592, 1120, 1920],
  [193, 146, 164, 522, 324, 296, 1048, 592, 1120, 1920],
  [193, 274, 164, 522, 324, 152, 296, 592, 1120, 1920],
  [193, 274, 522, 164, 324, 296, 1048, 592, 1120, 1920],
  [259, 133, 162, 324, 200, 304, 552, 592, 1120, 1920]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [193, 50, 74, 164, 324, 1048, 296, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [193, 70, 274, 28, 292, 168, 328, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [193, 134, 266, 324, 152, 304, 552, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [193, 138, 290, 148, 324, 280, 552, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [193, 146, 164, 522, 324, 296, 1048, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [193, 274, 164, 522, 324, 152, 296, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [193, 274, 522, 164, 324, 296, 1048, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [259, 133, 162, 324, 200, 304, 552, 592, 1120, 1920] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common10
