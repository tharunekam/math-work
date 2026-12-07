import OMAStatements.S_oeis_a085807
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators

def W853Expected : Prop :=
  ∀ (n : ℕ) (b f : ℕ → ℕ), Set.MapsTo b (Set.Ico 1 n) (Set.Ico 1 n) →
    Set.MapsTo f (Set.Ico 1 n) (Set.Ico 1 n) →
    let distance (p : Equiv.Perm (Fin n)) (j : Fin n) := ((j.val : ℤ) - ((p j).val : ℤ)).natAbs
    let ds := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ j, p j ≠ j)
    let weight (g : ℕ → ℕ) (p : Equiv.Perm (Fin n)) : ℝ := ∏ j : Fin n, (g (distance p j) : ℝ)
    let occupancy (i : Fin n) : ℝ := ∑ p ∈ ds, ∑ j : Fin n,
      if distance p j = i.val then weight b p else 0
    (∑ p ∈ ds, weight b p * Real.log (weight f p / weight b p)) =
      ∑ i : Fin n, occupancy i * Real.log ((f i.val : ℝ) / (b i.val : ℝ))
