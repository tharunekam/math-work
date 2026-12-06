import OMAStatements.S_oeis_a085807
import Mathlib.Analysis.Convex.Jensen

open scoped BigOperators

def W853Expected : Prop :=
    ∀ (n : ℕ) (g : ℝ → ℝ) (a u v : Fin n → ℝ) (B : ℝ),
      ConvexOn ℝ (Set.Ici 0) g → AntitoneOn g (Set.Ici 0) → 0 < B →
      (∑ i, (a i)^2) = B^2 →
      g (∑ i, (u i + a i * v i)^2) ≤
        ∑ i, (a i)^2 / B^2 * g ((B * (u i / a i + v i))^2)
