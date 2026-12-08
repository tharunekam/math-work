module
public import CoreNormalized
public section
namespace E19Negative.Common24

def rows : List (List Nat) := [
  [49, 146, 644, 552, 2084, 1160, 2128, 1296, 1120, 2432, 3584],
  [49, 2066, 100, 88, 2088, 1168, 800, 704, 1344, 2432, 3584],
  [49, 2066, 2060, 292, 1064, 1168, 784, 1344, 2144, 2432, 3584],
  [521, 518, 74, 131, 268, 2192, 1296, 1184, 2336, 448, 3584],
  [529, 1216, 546, 644, 152, 584, 1312, 336, 2144, 2432, 3584],
  [529, 546, 276, 296, 580, 648, 2128, 1184, 1344, 2432, 3584],
  [529, 704, 82, 2068, 776, 1048, 176, 2144, 1344, 2432, 3584],
  [545, 2114, 1092, 776, 656, 1058, 2084, 168, 304, 448, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [49, 146, 644, 552, 2084, 1160, 2128, 1296, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [49, 2066, 100, 88, 2088, 1168, 800, 704, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [49, 2066, 2060, 292, 1064, 1168, 784, 1344, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [521, 518, 74, 131, 268, 2192, 1296, 1184, 2336, 448, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [529, 1216, 546, 644, 152, 584, 1312, 336, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [529, 546, 276, 296, 580, 648, 2128, 1184, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [529, 704, 82, 2068, 776, 1048, 176, 2144, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [545, 2114, 1092, 776, 656, 1058, 2084, 168, 304, 448, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common24
