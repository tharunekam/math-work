module
public import CoreNormalized

public section
namespace E19Negative.Common04

def rows : List (List Nat) := [
  [67, 37, 1034, 1044, 200, 176, 296, 592, 1120, 1920],
  [67, 49, 1044, 290, 168, 196, 328, 592, 1120, 1920],
  [67, 134, 76, 392, 336, 656, 608, 1184, 2240, 3840],
  [69, 38, 545, 322, 524, 276, 296, 592, 1120, 1920],
  [69, 41, 38, 1042, 1036, 200, 304, 592, 1120, 1920],
  [69, 41, 38, 1042, 1036, 328, 304, 592, 1120, 1920],
  [69, 49, 1034, 290, 44, 1044, 328, 592, 1120, 1920],
  [69, 74, 131, 140, 2096, 400, 608, 1184, 2240, 3840]
]

set_option maxHeartbeats 0 in
theorem rejected : rows.all (fun r => !(E19Obstruction.normalized r (fun _ : Fin 5 => 0))) = true := by
  decide +kernel

theorem five_colors_impossible (r : List Nat) (hr : r ∈ rows) :
    ¬ ∃ c : Nat → Fin 5, r.Pairwise fun a b => c a = c b → a &&& b = 0 := by
  apply E19Obstruction.normalized_impossible r 5
  have h := List.all_eq_true.mp rejected r hr
  simpa using h

#print axioms rejected
#print axioms five_colors_impossible

end E19Negative.Common04
