module
public import CoreNormalized

public section
namespace E19Negative.Common02

def rows : List (List Nat) := [
  [517, 273, 161, 294, 568, 960],
  [517, 266, 49, 82, 140, 276, 536, 992],
  [545, 194, 168, 148, 292, 584, 1136, 1920],
  [67, 50, 1044, 552, 196, 328, 592, 1120, 1920],
  [137, 386, 644, 104, 2096, 1104, 1184, 2240, 3840],
  [22, 67, 545, 522, 324, 200, 304, 592, 1120, 1920],
  [25, 69, 290, 194, 44, 276, 328, 592, 1120, 1920],
  [35, 44, 73, 322, 196, 1048, 304, 592, 1120, 1920]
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

end E19Negative.Common02
