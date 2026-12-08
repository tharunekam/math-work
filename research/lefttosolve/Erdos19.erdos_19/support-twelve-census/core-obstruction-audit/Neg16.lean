module
public import CoreNormalized
public section
namespace E19Negative.Common16

def rows : List (List Nat) := [
  [577, 134, 74, 100, 392, 336, 656, 1184, 2240, 3840],
  [577, 386, 276, 548, 328, 648, 1104, 1184, 2240, 3840],
  [641, 322, 76, 148, 392, 1104, 608, 1184, 2240, 3840],
  [641, 386, 524, 276, 328, 608, 1104, 1184, 2240, 3840],
  [1089, 642, 140, 84, 328, 400, 608, 1184, 2240, 3840],
  [2057, 74, 2066, 2084, 1092, 152, 112, 1184, 2240, 3840],
  [2081, 1090, 644, 2072, 328, 400, 608, 1184, 2240, 3840],
  [2113, 1154, 2060, 1044, 1064, 2096, 704, 1344, 2432, 3584]
]

set_option maxHeartbeats 0 in
private theorem item0 : E19Obstruction.normalized [577, 134, 74, 100, 392, 336, 656, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item1 : E19Obstruction.normalized [577, 386, 276, 548, 328, 648, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item2 : E19Obstruction.normalized [641, 322, 76, 148, 392, 1104, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item3 : E19Obstruction.normalized [641, 386, 524, 276, 328, 608, 1104, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item4 : E19Obstruction.normalized [1089, 642, 140, 84, 328, 400, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item5 : E19Obstruction.normalized [2057, 74, 2066, 2084, 1092, 152, 112, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item6 : E19Obstruction.normalized [2081, 1090, 644, 2072, 328, 400, 608, 1184, 2240, 3840] (fun _ : Fin 5 => 0) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem item7 : E19Obstruction.normalized [2113, 1154, 2060, 1044, 1064, 2096, 704, 1344, 2432, 3584] (fun _ : Fin 5 => 0) = false := by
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
end E19Negative.Common16
