module
public import CyclicShadowSearch
import all CyclicShadowSearch

set_option maxHeartbeats 250000000
set_option maxRecDepth 32768

public section
namespace E19CyclicShadow.EmptyShadow5
open E19CyclicShadow

def configurations : List (List Nat) := [
  [7, 392, 2096, 1104, 608, 656, 1184, 2240, 3840],
  [7, 2072, 1184, 800, 704, 1344, 2144, 2432, 3584],
  [19, 28, 2144, 1184, 800, 704, 1344, 2432, 3584],
  [7, 1048, 2088, 2128, 800, 704, 1184, 1344, 2432, 3584],
  [7, 328, 648, 2096, 400, 608, 1104, 1184, 2240, 3840],
  [145, 274, 532, 1048, 1184, 800, 704, 1344, 2432, 3584]]

private theorem failed : configurations.all (fun masks => !(canMatch (coOccurs masks) 12 supported)) = true := by
  decide +kernel

theorem excluded (masks : List Nat) (listed : masks ∈ configurations) :
    ¬ ∃ label decode : Fin 13 → Fin 13,
      (∀ x, decode (label x) = x) ∧ (∀ c, label (decode c) = c) ∧
      label (Fin.last 12) = 0 ∧
      ∀ x y, x ≠ y → coOccurs masks x y = false → label x + label y ≠ 0 := by
  apply no_cyclic_of_search
  have rejected := List.all_eq_true.mp failed masks listed
  simpa only [Bool.not_eq_true'] using rejected

#print axioms excluded
end E19CyclicShadow.EmptyShadow5
