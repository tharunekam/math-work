import WeightedCapSections

namespace W102.TernaryComponentBalance

open WeightedCapSections

abbrev Point := Fin 27

/-- The highest nonzero ternary digit of each normal is one. -/
def normals : List Nat := [1,3,4,5,9,10,11,12,13,14,15,16,17]

def scalar (u : Nat) (x : Point) : Nat :=
  ((u % 3) * (x.val % 3) +
    (u / 3 % 3) * (x.val / 3 % 3) +
    (u / 9 % 3) * (x.val / 9 % 3)) % 3

def cohyperplanar (u : Nat) (y x : Point) : Nat :=
  if scalar u y = scalar u x then 1 else 0

def atPoint (y x : Point) : Nat := if y = x then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Counting affine hyperplanes through an ordered pair gives thirteen or four. -/
theorem hyperplanes_through_pair : ∀ y x : Point,
    total normals (fun u => cohyperplanar u y x) = 4 + 9 * atPoint y x := by
  decide

/-- A 27-element multiset having mass nine in every ternary affine
hyperplane has mass one at every point. The list may contain duplicates. -/
theorem unit_fibres_of_balanced_components (xs : List Point)
    (hlength : xs.length = 27)
    (balanced : ∀ u ∈ normals, ∀ y, total xs (cohyperplanar u y) = 9) (y : Point) :
    total xs (atPoint y) = 1 := by
  have planes : total normals (fun u => total xs (cohyperplanar u y)) = 117 := by
    calc
      _ = total normals (fun _ => 9) :=
        total_congr normals _ _ (fun u hu => balanced u hu y)
      _ = 117 := by decide
  have points : total xs (fun x => 4 + 9 * atPoint y x) = 117 := by
    calc
      _ = total xs (fun x => total normals (fun u => cohyperplanar u y x)) :=
        total_congr xs _ _ (fun x _ => (hyperplanes_through_pair y x).symm)
      _ = total normals (fun u => total xs (cohyperplanar u y)) :=
        (transpose normals xs (fun u x => cohyperplanar u y x)).symm
      _ = 117 := planes
  rw [total_add xs (fun _ => 4) (fun x => 9 * atPoint y x),
      total_const xs 4, total_scale xs 9 (atPoint y), hlength] at points
  omega

end W102.TernaryComponentBalance
