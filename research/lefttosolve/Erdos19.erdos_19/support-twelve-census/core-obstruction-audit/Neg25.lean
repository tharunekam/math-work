module
public import CoreNormalized
public section
namespace E19Negative.Common25

def rows : List (List Nat) := [
  [545, 642, 292, 196, 2088, 1168, 776, 592, 1120, 2432, 3584],
  [545, 642, 536, 292, 196, 1064, 1168, 1344, 2144, 2432, 3584],
  [545, 770, 524, 52, 280, 208, 2144, 1184, 1344, 2432, 3584],
  [577, 2114, 1092, 776, 656, 1058, 2084, 168, 304, 448, 3584],
  [577, 280, 2114, 532, 200, 2060, 2096, 800, 1344, 2432, 3584],
  [577, 518, 74, 84, 552, 2192, 1296, 1184, 2336, 448, 3584],
  [577, 656, 770, 524, 84, 2072, 2144, 304, 1344, 2432, 3584],
  [641, 2144, 162, 148, 584, 292, 1064, 560, 1344, 2432, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [545, 642, 292, 196, 2088, 1168, 776, 592, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [545, 642, 536, 292, 196, 1064, 1168, 1344, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [545, 770, 524, 52, 280, 208, 2144, 1184, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [577, 2114, 1092, 776, 656, 1058, 2084, 168, 304, 448, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [577, 280, 2114, 532, 200, 2060, 2096, 800, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [577, 518, 74, 84, 552, 2192, 1296, 1184, 2336, 448, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [577, 656, 770, 524, 84, 2072, 2144, 304, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [641, 2144, 162, 148, 584, 292, 1064, 560, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common25
