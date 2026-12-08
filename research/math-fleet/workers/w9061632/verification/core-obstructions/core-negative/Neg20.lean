module
public import CoreNormalized
public section
namespace E19Negative.Common20

def rows : List (List Nat) := [
  [193, 776, 74, 644, 1064, 324, 1104, 2072, 2144, 2432, 3584],
  [193, 832, 74, 644, 268, 1064, 1104, 2072, 2144, 2432, 3584],
  [2051, 1029, 1034, 2060, 304, 208, 672, 832, 1120, 2432, 3584],
  [2051, 49, 770, 44, 84, 644, 1284, 2072, 2144, 2432, 3584],
  [2051, 88, 276, 1064, 1154, 770, 2060, 2096, 1344, 2432, 3584],
  [2053, 1288, 2114, 276, 1156, 584, 2088, 1104, 352, 2432, 3584],
  [2053, 82, 772, 584, 304, 656, 1344, 2072, 2144, 2432, 3584],
  [2053, 98, 1156, 584, 304, 2088, 2128, 672, 1344, 2432, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [193, 776, 74, 644, 1064, 324, 1104, 2072, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [193, 832, 74, 644, 268, 1064, 1104, 2072, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [2051, 1029, 1034, 2060, 304, 208, 672, 832, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [2051, 49, 770, 44, 84, 644, 1284, 2072, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [2051, 88, 276, 1064, 1154, 770, 2060, 2096, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [2053, 1288, 2114, 276, 1156, 584, 2088, 1104, 352, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [2053, 82, 772, 584, 304, 656, 1344, 2072, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [2053, 98, 1156, 584, 304, 2088, 2128, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common20
