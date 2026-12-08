module
public import CoreNormalized

public section
namespace E19Negative.Common00

def rows : List (List Nat) := [
  [37, 25, 22, 42, 76, 112],
  [41, 38, 74, 147, 284, 480],
  [69, 41, 38, 74, 140, 240],
  [76, 148, 292, 519, 568, 960],
  [97, 162, 292, 552, 1072, 1984],
  [133, 73, 70, 138, 268, 496],
  [137, 81, 74, 146, 284, 480],
  [162, 148, 292, 519, 568, 960]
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

end E19Negative.Common00
