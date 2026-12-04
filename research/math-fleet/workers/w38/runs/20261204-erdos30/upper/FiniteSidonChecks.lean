import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

namespace W38.FiniteSidonChecks

def marks : Fin 5 → ℕ := ![0, 1, 4, 9, 11]

def positiveDifferences : Finset ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin 5 × Fin 5 => p.2 < p.1)).image
      (fun p => marks p.1 - marks p.2)

theorem marks_strictMono : StrictMono marks := by decide

theorem positive_difference_unique :
    ∀ i j u v : Fin 5,
      j < i → v < u →
      marks i - marks j = marks u - marks v →
      i = u ∧ j = v := by decide

theorem positiveDifferences_exact :
    positiveDifferences = {1, 2, 3, 4, 5, 7, 8, 9, 10, 11} := by decide

theorem missing_six : 6 ∉ positiveDifferences := by decide

theorem five_present : 5 ∈ positiveDifferences := by decide

def extension (y : Fin 21) : Fin 5 → ℕ := ![0, 1, 4, 9, y.val]

def cyclicDifference (p : Fin 5 → ℕ) (i j : Fin 5) : ℕ :=
  (p i + 21 - p j) % 21

def CyclicDifferenceUnique (p : Fin 5 → ℕ) : Prop :=
  ∀ i j u v : Fin 5,
    i ≠ j → u ≠ v →
    cyclicDifference p i j = cyclicDifference p u v →
    i = u ∧ j = v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem no_cyclic_extension :
    ∀ y : Fin 21, ¬ CyclicDifferenceUnique (extension y) := by
  unfold CyclicDifferenceUnique
  decide

end W38.FiniteSidonChecks
