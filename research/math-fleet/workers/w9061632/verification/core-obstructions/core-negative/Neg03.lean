module
public import CoreNormalized

public section
namespace E19Negative.Common03

def rows : List (List Nat) := [
  [35, 44, 1033, 1042, 196, 176, 328, 592, 1120, 1920],
  [37, 42, 1033, 1042, 196, 176, 328, 592, 1120, 1920],
  [37, 42, 1042, 1036, 196, 176, 328, 592, 1120, 1920],
  [37, 67, 42, 196, 1048, 176, 328, 592, 1120, 1920],
  [37, 70, 1034, 1044, 200, 176, 296, 592, 1120, 1920],
  [41, 38, 1029, 322, 76, 1048, 304, 592, 1120, 1920],
  [49, 42, 73, 164, 194, 324, 1048, 592, 1120, 1920],
  [67, 37, 162, 324, 200, 304, 552, 592, 1120, 1920]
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

end E19Negative.Common03
