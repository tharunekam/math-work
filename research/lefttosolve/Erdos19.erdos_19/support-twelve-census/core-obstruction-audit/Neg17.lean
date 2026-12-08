module
public import CoreNormalized
public section
namespace E19Negative.Common17

def rows : List (List Nat) := [
  [1027, 2054, 546, 580, 328, 208, 1160, 1296, 1120, 2432, 3584],
  [1029, 521, 194, 2051, 532, 1048, 176, 336, 2144, 2432, 3584],
  [1029, 704, 70, 1296, 140, 548, 328, 2128, 1120, 2432, 3584],
  [1033, 2072, 1154, 2116, 148, 168, 1072, 704, 1344, 2432, 3584],
  [1089, 1284, 578, 1042, 296, 2060, 1160, 336, 2144, 2432, 3584],
  [1089, 584, 194, 1036, 644, 152, 1312, 336, 2144, 2432, 3584],
  [1089, 672, 98, 2116, 584, 1160, 1072, 2192, 2336, 448, 3584],
  [1153, 44, 138, 1044, 262, 536, 800, 704, 1344, 2432, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [1027, 2054, 546, 580, 328, 208, 1160, 1296, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [1029, 521, 194, 2051, 532, 1048, 176, 336, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [1029, 704, 70, 1296, 140, 548, 328, 2128, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [1033, 2072, 1154, 2116, 148, 168, 1072, 704, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [1089, 1284, 578, 1042, 296, 2060, 1160, 336, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [1089, 584, 194, 1036, 644, 152, 1312, 336, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [1089, 672, 98, 2116, 584, 1160, 1072, 2192, 2336, 448, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [1153, 44, 138, 1044, 262, 536, 800, 704, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common17
