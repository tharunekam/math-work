import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_364725

/-- A simplicial complex on `Fin m`: nonempty faces, closed under nonempty subsets. -/
def IsComplex {m : ℕ} (X : Finset (Finset (Fin m))) : Prop :=
  (∀ s ∈ X, s.Nonempty) ∧ ∀ s ∈ X, ∀ t : Finset (Fin m), t.Nonempty → t ⊆ s → t ∈ X

/-- Dimension exactly `n`. -/
def HasDim {m : ℕ} (X : Finset (Finset (Fin m))) (n : ℕ) : Prop :=
  (∃ s ∈ X, s.card = n + 1) ∧ ∀ s ∈ X, s.card ≤ n + 1

/-- The orientation sign of the vertex `v` in the face `s`. -/
def sgn {m : ℕ} (s : Finset (Fin m)) (v : Fin m) : ℤ :=
  (-1) ^ (s.filter (· < v)).card

/-- The coefficient of `t` in the boundary of the chain `c`. -/
def bd {m : ℕ} (c : Finset (Fin m) → ℤ) (t : Finset (Fin m)) : ℤ :=
  ∑ v ∈ Finset.univ \ t, sgn (insert v t) v * c (insert v t)

/-- `c` is a `p`-chain of `X`. -/
def IsChain {m : ℕ} (X : Finset (Finset (Fin m))) (p : ℕ) (c : Finset (Fin m) → ℤ) : Prop :=
  ∀ s, c s ≠ 0 → s ∈ X ∧ s.card = p + 1

/-- All reduced integral homology groups `H̃_p`, `p ≥ 0`, vanish. -/
def Acyclic {m : ℕ} (X : Finset (Finset (Fin m))) : Prop :=
  ∀ p : ℕ, ∀ c : Finset (Fin m) → ℤ, IsChain X p c → (∀ t, bd c t = 0) →
    ∃ d : Finset (Fin m) → ℤ, IsChain X (p + 1) d ∧ ∀ s, bd d s = c s

end OMA.S_mo_364725

