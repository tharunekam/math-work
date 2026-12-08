module
public import CoreNormalized

public section
namespace E19Negative.Common01

def rows : List (List Nat) := [
  [193, 322, 580, 1096, 2160, 3968],
  [259, 38, 74, 146, 284, 480],
  [259, 81, 74, 146, 284, 480],
  [265, 145, 138, 274, 540, 992],
  [515, 70, 138, 274, 540, 992],
  [515, 265, 138, 274, 540, 992],
  [517, 76, 148, 294, 568, 960],
  [517, 273, 148, 294, 568, 960]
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

end E19Negative.Common01
