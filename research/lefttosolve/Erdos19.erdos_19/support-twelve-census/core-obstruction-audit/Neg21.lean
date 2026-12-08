module
public import CoreNormalized
public section
namespace E19Negative.Common21

def rows : List (List Nat) := [
  [2065, 194, 1092, 644, 584, 1160, 176, 336, 2144, 2432, 3584],
  [2065, 2114, 2060, 276, 536, 112, 800, 704, 1344, 2432, 3584],
  [2081, 2114, 2060, 164, 200, 1072, 592, 800, 1344, 2432, 3584],
  [2113, 262, 138, 1042, 546, 196, 328, 592, 1120, 2432, 3584],
  [2113, 584, 194, 84, 2088, 140, 1168, 672, 1344, 2432, 3584],
  [2113, 656, 194, 140, 2068, 88, 1184, 608, 1344, 2432, 3584],
  [2113, 70, 2082, 164, 1160, 656, 584, 1104, 352, 2432, 3584],
  [25, 532, 552, 2114, 1154, 259, 268, 304, 1344, 2432, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [2065, 194, 1092, 644, 584, 1160, 176, 336, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [2065, 2114, 2060, 276, 536, 112, 800, 704, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [2081, 2114, 2060, 164, 200, 1072, 592, 800, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [2113, 262, 138, 1042, 546, 196, 328, 592, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [2113, 584, 194, 84, 2088, 140, 1168, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [2113, 656, 194, 140, 2068, 88, 1184, 608, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [2113, 70, 2082, 164, 1160, 656, 584, 1104, 352, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [25, 532, 552, 2114, 1154, 259, 268, 304, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common21
