module
public import CyclicShadowSearch
import all CyclicShadowSearch

set_option maxHeartbeats 250000000
set_option maxRecDepth 32768

public section
namespace E19CyclicShadow.EmptyShadow0
open E19CyclicShadow

def configurations : List (List Nat) := [
  [7, 1064, 584, 560, 1104, 2144, 3968],
  [7, 1096, 648, 592, 1168, 2272, 3840],
  [7, 2072, 648, 592, 1168, 2272, 3840],
  [7, 328, 304, 592, 1176, 2272, 3840],
  [7, 2072, 304, 592, 1168, 2272, 3840],
  [37, 25, 22, 42, 76, 112, 3968]]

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
end E19CyclicShadow.EmptyShadow0
