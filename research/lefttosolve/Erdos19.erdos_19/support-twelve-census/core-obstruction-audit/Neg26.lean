module
public import CoreNormalized
public section
namespace E19Negative.Common26

def rows : List (List Nat) := [
  [67, 1030, 522, 784, 672, 2116, 1096, 208, 352, 2432, 3584],
  [67, 1156, 648, 290, 2066, 580, 1096, 336, 2144, 2432, 3584],
  [67, 2054, 546, 1288, 1168, 580, 200, 336, 1120, 2432, 3584],
  [67, 704, 148, 552, 138, 76, 2128, 1184, 1344, 2432, 3584],
  [69, 134, 1044, 2084, 776, 200, 592, 672, 1344, 2432, 3584],
  [769, 26, 1154, 524, 276, 296, 560, 704, 1344, 2432, 3584],
  [769, 50, 296, 592, 644, 1284, 2054, 2072, 2144, 2432, 3584],
  [769, 518, 74, 2128, 1120, 648, 268, 1296, 2336, 448, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [67, 1030, 522, 784, 672, 2116, 1096, 208, 352, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [67, 1156, 648, 290, 2066, 580, 1096, 336, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [67, 2054, 546, 1288, 1168, 580, 200, 336, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [67, 704, 148, 552, 138, 76, 2128, 1184, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [69, 134, 1044, 2084, 776, 200, 592, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [769, 26, 1154, 524, 276, 296, 560, 704, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [769, 50, 296, 592, 644, 1284, 2054, 2072, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [769, 518, 74, 2128, 1120, 648, 268, 1296, 2336, 448, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common26
