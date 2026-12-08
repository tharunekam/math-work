module
public import CoreNormalized

public section
namespace E19Negative.Common05

def rows : List (List Nat) := [
  [69, 134, 1096, 392, 336, 656, 608, 1184, 2240, 3840],
  [69, 274, 194, 28, 292, 168, 328, 592, 1120, 1920],
  [69, 386, 140, 1096, 336, 608, 656, 1184, 2240, 3840],
  [73, 42, 164, 194, 324, 1048, 304, 592, 1120, 1920],
  [73, 49, 1034, 1044, 322, 548, 296, 592, 1120, 1920],
  [73, 82, 100, 131, 261, 518, 152, 296, 560, 960],
  [73, 529, 522, 146, 28, 196, 168, 336, 608, 896],
  [73, 1041, 1034, 290, 324, 548, 56, 592, 1120, 1920]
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

end E19Negative.Common05
