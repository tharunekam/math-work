import OMAStatements.S_oeis_a085807
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
open OMA.S_oeis_a085807

def W853Expected : Prop :=
  ∀ (n : ℕ) (base target : ℕ → ℕ), base 0 = 0 → target 0 = 0 →
    Set.MapsTo base (Set.Ico 1 n) (Set.Ico 1 n) →
    Set.MapsTo target (Set.Ico 1 n) (Set.Ico 1 n) →
    let w (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
      ∏ i : Fin n, ((toeplitzMatrix n g i (σ i) : ℤ) : ℝ)
    let B : ℝ := matrixPerm (toeplitzMatrix n base)
    let T : ℝ := matrixPerm (toeplitzMatrix n target)
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i),
      w base σ * Real.log (w target σ / w base σ)) ≤ B * Real.log (T / B)
