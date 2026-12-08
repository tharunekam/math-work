module
public import CoreNormalized
public section
namespace E19Negative.Common23

def rows : List (List Nat) := [
  [289, 2120, 770, 2084, 524, 280, 592, 672, 1344, 2432, 3584],
  [289, 38, 522, 268, 56, 784, 2144, 1184, 1344, 2432, 3584],
  [289, 546, 772, 280, 584, 656, 2144, 1184, 1344, 2432, 3584],
  [321, 2054, 290, 196, 1096, 776, 592, 1296, 2144, 2432, 3584],
  [41, 648, 74, 2060, 280, 2128, 1184, 608, 1344, 2432, 3584],
  [41, 776, 1058, 1156, 2060, 152, 608, 304, 1344, 2432, 3584],
  [41, 800, 1154, 656, 2084, 328, 1036, 1296, 1120, 2432, 3584],
  [49, 1154, 644, 530, 1060, 296, 336, 2072, 2144, 2432, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [289, 2120, 770, 2084, 524, 280, 592, 672, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [289, 38, 522, 268, 56, 784, 2144, 1184, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [289, 546, 772, 280, 584, 656, 2144, 1184, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [321, 2054, 290, 196, 1096, 776, 592, 1296, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [41, 648, 74, 2060, 280, 2128, 1184, 608, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [41, 776, 1058, 1156, 2060, 152, 608, 304, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [41, 800, 1154, 656, 2084, 328, 1036, 1296, 1120, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [49, 1154, 644, 530, 1060, 296, 336, 2072, 2144, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common23
