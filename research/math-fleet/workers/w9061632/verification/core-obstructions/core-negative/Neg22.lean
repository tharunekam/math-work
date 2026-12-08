module
public import CoreNormalized
public section
namespace E19Negative.Common22

def rows : List (List Nat) := [
  [259, 546, 1030, 772, 1160, 1104, 2120, 2192, 2336, 448, 3584],
  [265, 642, 580, 1064, 1296, 2114, 2180, 2072, 2336, 448, 3584],
  [265, 642, 580, 1090, 2180, 2072, 1064, 1296, 2336, 448, 3584],
  [273, 1036, 2066, 148, 776, 2084, 2120, 1072, 1344, 2432, 3584],
  [273, 146, 641, 770, 1092, 1064, 2084, 2120, 112, 2432, 3584],
  [273, 656, 1042, 1036, 84, 800, 2072, 1184, 1344, 2432, 3584],
  [289, 1184, 546, 268, 580, 656, 104, 2096, 1344, 2432, 3584],
  [289, 162, 1092, 584, 145, 274, 532, 1048, 2144, 2432, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [259, 546, 1030, 772, 1160, 1104, 2120, 2192, 2336, 448, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [265, 642, 580, 1064, 1296, 2114, 2180, 2072, 2336, 448, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [265, 642, 580, 1090, 2180, 2072, 1064, 1296, 2336, 448, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [273, 1036, 2066, 148, 776, 2084, 2120, 1072, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [273, 146, 641, 770, 1092, 1064, 2084, 2120, 112, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [273, 656, 1042, 1036, 84, 800, 2072, 1184, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [289, 1184, 546, 268, 580, 656, 104, 2096, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [289, 162, 1092, 584, 145, 274, 532, 1048, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common22
