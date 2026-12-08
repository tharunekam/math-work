import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-
MathOverflow 20135, the actual counting question for g(n) = n log n.
Graphs are labeled by Fin n. Powers n^(C*n) and eventual domination of
every n^(t*n) express factorial and superfactorial speeds respectively.
For n > 0 and x >= 0, x*log x < n is equivalent to x being below
the positive inverse of x*log x. Thus localClosure uses exactly the
cutoff c*g^{-1}(n), without choosing a representation of the inverse.
Source: https://mathoverflow.net/questions/20135
-/

namespace OMA.S_mo_20135

open Filter

def GraphClass := (n : ℕ) → Set (SimpleGraph (Fin n))

def Hereditary (A : GraphClass) : Prop :=
  ∀ (m n : ℕ) (f : Fin m ↪ Fin n) (G : SimpleGraph (Fin n)),
    G ∈ A n → G.comap f ∈ A m

noncomputable def speed (A : GraphClass) (n : ℕ) : ℕ := Nat.card (A n)

def factorialSpeed (A : GraphClass) : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, speed A n ≤ n ^ (C * n)

def superfactorialSpeed (A : GraphClass) : Prop :=
  ∀ t : ℕ, ∀ᶠ n : ℕ in atTop, n ^ (t * n) ≤ speed A n

noncomputable def localClosure (A : GraphClass) (c : ℝ) : GraphClass :=
  fun n => {G | ∀ (m : ℕ) (f : Fin m ↪ Fin n),
    ((m : ℝ) / c) * Real.log ((m : ℝ) / c) < (n : ℝ) → G.comap f ∈ A m}

theorem main : ∃ A : GraphClass, Hereditary A ∧ factorialSpeed A ∧
    ∃ c : ℝ, 0 < c ∧ superfactorialSpeed (localClosure A c) := by
  sorry

end OMA.S_mo_20135
