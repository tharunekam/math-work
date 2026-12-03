import OMAStatements.S_mo_489584

/-!
# Precise proposed interfaces for the structural arguments

These declarations are definitions of propositions, not proofs of them.
The supporting paper arguments are independently reviewed in
`STRUCTURAL_REVIEW.md`; the runtime lock has prevented Lean checking.
Nothing in this file is a solution of the registered root theorem.
-/

namespace OMA.CoinFinite489584

open OMA.S_mo_489584

/-- The single-total version of `UniqueSSR`, also meaningful at zero. -/
def UniqueAt (S : Set ℕ) (n : ℕ) : Prop :=
  ∃ M : Multiset ℕ, IsRep S n M ∧
    (∀ N : Multiset ℕ, IsRep S n N → M.card ≤ N.card) ∧
    (∀ N : Multiset ℕ, IsRep S n N → N.card = M.card → N = M)

def IsShortest (S : Set ℕ) (n : ℕ) (M : Multiset ℕ) : Prop :=
  IsRep S n M ∧ ∀ N : Multiset ℕ, IsRep S n N → M.card ≤ N.card

def DistinctSubsetSums (S : Set ℕ) : Prop :=
  ∀ A B : Finset ℕ, (∀ a ∈ A, a ∈ S) → (∀ b ∈ B, b ∈ S) →
    A.val.sum = B.val.sum → A = B

/-- Proposed finite nonmaximum-coin bound. -/
def NonmaximumCoinBound : Prop :=
  ∀ (F : Finset ℕ) (m : ℕ), (∀ a ∈ F, 0 < a) → m ∈ F →
    (∀ a ∈ F, a ≤ m) →
    ∀ (n : ℕ) (R : Multiset ℕ), IsShortest (F : Set ℕ) n R →
      (R.filter (fun a => a ≠ m)).card < m

/-- Proposed finite test criterion; only positive totals through the threshold
must be checked, because zero has the unique empty shortest representation. -/
def FiniteThresholdCriterion : Prop :=
  ∀ (F : Finset ℕ) (m : ℕ), (∀ a ∈ F, 0 < a) → 1 ∈ F → m ∈ F →
    (∀ a ∈ F, a ≤ m) →
    (∀ n : ℕ, 1 ≤ n → n ≤ (m - 1) ^ 2 → UniqueAt (F : Set ℕ) n) →
    UniqueSSR (F : Set ℕ)

/-- Proposed finite common-optimum theorem, proved on paper by the Apéry argument. -/
def FiniteCommonOptimum : Prop :=
  ∀ F : Finset ℕ, (∀ a ∈ F, 0 < a) → 1 ∈ F → UniqueSSR (F : Set ℕ) →
    ∃ (n : ℕ) (R : Multiset ℕ), IsShortest (F : Set ℕ) n R ∧
      ∀ a ∈ F, a ∈ R

def FiniteDissociation : Prop :=
  ∀ F : Finset ℕ, (∀ a ∈ F, 0 < a) → 1 ∈ F → UniqueSSR (F : Set ℕ) →
    DistinctSubsetSums (F : Set ℕ)

/-- Interface avoiding a chosen canonical representation: `length` records the
cardinality of a shortest representation at every total. -/
def IsShortestLength (S : Set ℕ) (length : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ R : Multiset ℕ, IsShortest S n R ∧ R.card = length n

/-- Proposed infinite maximum-principle bridge. This assumes unbounded shortest
lengths explicitly; deriving that premise for the root remains open here. -/
def UnboundedLengthDissociation : Prop :=
  ∀ (S : Set ℕ) (length : ℕ → ℕ), (∀ a ∈ S, 0 < a) → 1 ∈ S →
    (∀ K : ℕ, ∃ b ∈ S, K < b) → UniqueSSR S → IsShortestLength S length →
    (∀ K : ℕ, ∃ n : ℕ, K < length n) → DistinctSubsetSums S

/-- Quantitative consequence of the maximum principle: the first nonbinary
denomination B+r forces a global upper bound k on shortest lengths, B=2^k. -/
def FirstDeviationBoundsLength : Prop :=
  ∀ (S : Set ℕ) (length : ℕ → ℕ), (∀ a ∈ S, 0 < a) →
    (∀ K : ℕ, ∃ b ∈ S, K < b) → UniqueSSR S → IsShortestLength S length →
    ∀ k A r : ℕ, A = 2 ^ k + r → 0 < r → r < 2 ^ k → A ∈ S →
      (∀ j ≤ k, 2 ^ j ∈ S) →
      (∀ x ∈ S, x < A → ∃ j ≤ k, x = 2 ^ j) →
      ∀ n : ℕ, length n ≤ k

end OMA.CoinFinite489584
