module
public import CoreNormalized

public section
namespace E19Negative.Common06

def rows : List (List Nat) := [
  [81, 98, 324, 392, 584, 2096, 656, 1184, 2240, 3840],
  [81, 98, 2068, 2088, 580, 1096, 656, 1184, 2240, 3840],
  [81, 146, 388, 328, 648, 2096, 608, 1184, 2240, 3840],
  [81, 322, 148, 100, 392, 584, 2096, 1184, 2240, 3840],
  [81, 386, 76, 148, 648, 2096, 608, 1184, 2240, 3840],
  [81, 386, 100, 148, 328, 648, 2096, 1184, 2240, 3840],
  [81, 578, 148, 100, 648, 1096, 2096, 1184, 2240, 3840],
  [97, 70, 88, 259, 517, 138, 148, 296, 560, 960]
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

end E19Negative.Common06
