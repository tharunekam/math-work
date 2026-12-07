import Mathlib

open Filter
open scoped BigOperators Topology

noncomputable section

namespace W28ReferenceDistinctMidPrimeWindow

/-- Natural density, using zero only when the defining limit does not exist. -/
def frequency (P : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 n).filter P).card : ℝ) / (n : ℝ)

def density (P : ℕ → Prop) : ℝ := by
  classical
  exact max 0 (if h : ∃ a : ℝ, Tendsto (frequency P) atTop (𝓝 a)
    then Classical.choose h else 0)

/-- The natural-density CDF of the ordinary totient ratio. -/
def ratio (n : ℕ) : ℝ := (Nat.totient n : ℝ) / (n : ℝ)
def eulerCDF (x : ℝ) : ℝ := density (fun n => ratio n ≤ x)

def ell (H : ℕ) : ℝ := Real.log (Real.log (H : ℝ))
def order (H : ℕ) : ℕ := ⌊(2 / 5 : ℝ) * ell H⌋₊
def rankCut (H : ℕ) : ℕ := ⌈(7 / 5 : ℝ) * ell H⌉₊

def band (H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (H + 1)).filter (fun p =>
    Nat.Prime p ∧ (Real.log (H : ℝ)) ^ (1 / 50 : ℝ) < (p : ℝ) ∧
    (p : ℝ) ≤ (H : ℝ) ^ ((ell H) ^ (-(1 / 4 : ℝ))))

def markCount (H n : ℕ) : ℕ := by
  classical
  exact ((band H).filter (fun p => p ∣ n)).card

def bucket (x : ℝ) (H j : ℕ) : ℝ := density (fun n =>
  x + 1 / (H : ℝ) < ratio n ∧ ratio n < x + 2 / (H : ℝ) ∧ markCount H n = j)

def highMass (x : ℝ) (H : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ((band H).card + 1),
    if rankCut H ≤ j then bucket x H j else 0

def markedMoment (x : ℝ) (H : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ((band H).card + 1),
    bucket x H j * (Nat.choose j (order H) : ℝ)

/-- Unconditioned expectation of the number of distinct marked subsets of this order. -/
def tupleMean (H : ℕ) : ℝ :=
  ∑ S ∈ (band H).powersetCard (order H), ∏ p ∈ S, (1 / (p : ℝ))

def entropyGap : ℝ := (7 / 5 : ℝ) * Real.log (7 / 5 : ℝ) - 2 / 5

/-- Analytic rank and positive-density input proved in the accompanying paper. -/
def RankMassAt (x : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → HasDerivAt eulerCDF d x →
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ H : ℕ, M ≤ H → c ≤ (H : ℝ) * highMass x H

/-- The elementary Stirling and prime-reciprocal input, with strict entropy margin. -/
def BinomialAmplification : Prop :=
  ∀ δ : ℝ, δ < entropyGap → ∀ c : ℝ, 0 < c →
    ∃ M : ℕ, ∀ H : ℕ, M ≤ H →
      tupleMean H * (Real.log (H : ℝ)) ^ δ <
        c * (Nat.choose (rankCut H) (order H) : ℝ)

/-- The outstanding cofinal estimate on the same ordinary Euler law. -/
def ResidualUpperAt (x δ : ℝ) : Prop :=
  ∀ M : ℕ, ∃ H : ℕ, M ≤ H ∧
    (H : ℝ) * markedMoment x H ≤ tupleMean H * (Real.log (H : ℝ)) ^ δ

end W28ReferenceDistinctMidPrimeWindow

open W28ReferenceDistinctMidPrimeWindow

/-- Independent expected type using the actual ordinary Euler frequency definitions. -/
def W28Expected : Prop :=
  ∀ (x δ : ℝ), δ < entropyGap → RankMassAt x →
    BinomialAmplification → ResidualUpperAt x δ →
    ¬ ∃ d : ℝ, 0 < d ∧ HasDerivAt eulerCDF d x

end
