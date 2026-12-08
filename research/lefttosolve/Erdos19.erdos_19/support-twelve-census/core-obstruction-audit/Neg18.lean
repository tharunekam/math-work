module
public import CoreNormalized
public section
namespace E19Negative.Common18

def rows : List (List Nat) := [
  [1153, 704, 770, 524, 148, 88, 2144, 560, 1344, 2432, 3584],
  [1153, 770, 644, 552, 176, 200, 592, 1344, 2144, 2432, 3584],
  [1281, 2060, 1090, 280, 580, 1060, 1160, 2128, 352, 2432, 3584],
  [1281, 2116, 1154, 2066, 268, 584, 2088, 1104, 352, 2432, 3584],
  [13, 193, 522, 532, 1030, 2072, 2144, 1184, 1344, 2432, 3584],
  [13, 193, 522, 532, 1184, 1344, 2054, 2072, 2144, 2432, 3584],
  [131, 69, 74, 140, 2128, 656, 608, 1184, 1344, 2432, 3584],
  [137, 2120, 522, 44, 196, 784, 1048, 672, 1344, 2432, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [1153, 704, 770, 524, 148, 88, 2144, 560, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [1153, 770, 644, 552, 176, 200, 592, 1344, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [1281, 2060, 1090, 280, 580, 1060, 1160, 2128, 352, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [1281, 2116, 1154, 2066, 268, 584, 2088, 1104, 352, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [13, 193, 522, 532, 1030, 2072, 2144, 1184, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [13, 193, 522, 532, 1184, 1344, 2054, 2072, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [131, 69, 74, 140, 2128, 656, 608, 1184, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [137, 2120, 522, 44, 196, 784, 1048, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common18
