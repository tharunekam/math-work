module
public import CoreNormalized
public section
namespace E19Negative.Common19

def rows : List (List Nat) := [
  [137, 2120, 522, 644, 1064, 784, 208, 608, 1344, 2432, 3584],
  [145, 1042, 1060, 200, 532, 280, 2144, 672, 1344, 2432, 3584],
  [145, 530, 196, 584, 276, 1048, 2096, 672, 1344, 2432, 3584],
  [145, 800, 2066, 164, 1064, 276, 536, 1104, 2144, 2432, 3584],
  [161, 194, 548, 1092, 648, 1168, 2088, 2128, 352, 2432, 3584],
  [193, 1184, 290, 1036, 656, 100, 552, 2096, 1344, 2432, 3584],
  [193, 1284, 70, 1168, 2060, 548, 584, 336, 1120, 2432, 3584],
  [193, 1288, 74, 152, 580, 552, 2060, 336, 1120, 2432, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [137, 2120, 522, 644, 1064, 784, 208, 608, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [145, 1042, 1060, 200, 532, 280, 2144, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [145, 530, 196, 584, 276, 1048, 2096, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [145, 800, 2066, 164, 1064, 276, 536, 1104, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [161, 194, 548, 1092, 648, 1168, 2088, 2128, 352, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [193, 1184, 290, 1036, 656, 100, 552, 2096, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [193, 1284, 70, 1168, 2060, 548, 584, 336, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [193, 1288, 74, 152, 580, 552, 2060, 336, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common19
