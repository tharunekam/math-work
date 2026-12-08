module
public import CoreNormalized
public section
namespace E19Negative.Common27

def rows : List (List Nat) := [
  [769, 522, 276, 2082, 2116, 296, 592, 672, 1344, 2432, 3584],
  [769, 560, 1282, 644, 1044, 1160, 296, 336, 1120, 2432, 3584],
  [81, 1168, 770, 532, 648, 2072, 608, 304, 1344, 2432, 3584],
  [97, 2082, 44, 84, 2120, 1168, 784, 672, 1344, 2432, 3584],
  [97, 2306, 1060, 584, 772, 1288, 2128, 2208, 304, 448, 3584],
  [97, 546, 580, 1096, 648, 2128, 784, 1184, 2336, 448, 3584],
  [97, 74, 50, 1156, 772, 2088, 2128, 672, 1344, 2432, 3584],
  [97, 800, 162, 580, 2308, 648, 1296, 1064, 2096, 448, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [769, 522, 276, 2082, 2116, 296, 592, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [769, 560, 1282, 644, 1044, 1160, 296, 336, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [81, 1168, 770, 532, 648, 2072, 608, 304, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [97, 2082, 44, 84, 2120, 1168, 784, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [97, 2306, 1060, 584, 772, 1288, 2128, 2208, 304, 448, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [97, 546, 580, 1096, 648, 2128, 784, 1184, 2336, 448, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [97, 74, 50, 1156, 772, 2088, 2128, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [97, 800, 162, 580, 2308, 648, 1296, 1064, 2096, 448, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common27
