module
public import CyclicShadowSearch
import all CyclicShadowSearch

set_option maxHeartbeats 250000000
set_option maxRecDepth 32768

public section
namespace E19CyclicShadow.EmptyShadow2
open E19CyclicShadow

def configurations : List (List Nat) := [
  [7, 2072, 336, 296, 584, 1168, 2272, 3840],
  [7, 2072, 392, 336, 584, 1168, 2272, 3840],
  [7, 552, 328, 304, 592, 1048, 2144, 3968],
  [7, 56, 1104, 656, 608, 1184, 2240, 3840],
  [7, 2072, 328, 304, 592, 1168, 2272, 3840],
  [19, 28, 1184, 800, 704, 1344, 2432, 3584]]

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
end E19CyclicShadow.EmptyShadow2
