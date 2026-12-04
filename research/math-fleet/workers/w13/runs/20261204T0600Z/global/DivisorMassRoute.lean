module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# An explicit sufficient short-interval divisor-mass route

The pointwise Erdos 647 budget implies a bound on every initial sum of backward
divisor counts. A strict violation of a sum bound therefore rejects an endpoint.
The converse fails, as the exact endpoint 60 shows below. A proposed analytic
lower bound is an explicit hypothesis, never a new axiom or an asserted theorem.
-/

@[expose] public section

namespace Erdos647DivisorMass

open Finset

/-- Pointwise finite budget, in the divisor-cardinality form. -/
def Good (n : ℕ) : Prop :=
  ∀ m : Fin n, (m : ℕ) + (m : ℕ).divisors.card ≤ n + 2

/-- Total divisor mass at backward shifts 1 through K. -/
def prefixMass (n K : ℕ) : ℕ :=
  ∑ i ∈ range K, (n - (i + 1)).divisors.card

/-- Backward shifts in the prefix at which the given divisor is present. -/
def divisorIncidences (n K d : ℕ) : Finset ℕ :=
  (range K).filter fun i => d ∈ (n - (i + 1)).divisors

theorem twice_sum_prefix_budgets (K : ℕ) :
    2 * (∑ i ∈ range K, (i + 3)) = K * (K + 5) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    nlinarith

/-- Summing all K pointwise budgets gives this necessary condition. -/
theorem good_prefix_mass_le {n K : ℕ} (hgood : Good n) (hK : K < n) :
    2 * prefixMass n K ≤ K * (K + 5) := by
  have hsum : prefixMass n K ≤ ∑ i ∈ range K, (i + 3) := by
    apply sum_le_sum
    intro i hi
    have hiK := mem_range.mp hi
    have him : n - (i + 1) < n := by omega
    have h := hgood ⟨n - (i + 1), him⟩
    change n - (i + 1) + (n - (i + 1)).divisors.card ≤ n + 2 at h
    omega
  exact (Nat.mul_le_mul_left 2 hsum).trans_eq (twice_sum_prefix_budgets K)

/-- Any strict prefix-mass excess rules out a pointwise-good endpoint. -/
theorem not_good_of_prefix_mass_excess {n K : ℕ} (hK : K < n)
    (hexcess : K * (K + 5) < 2 * prefixMass n K) : ¬ Good n := by
  intro hgood
  exact (Nat.not_lt_of_le (good_prefix_mass_le hgood hK)) hexcess

/-- Exact endpoint-dependent divisor-incidence double counting. No finite
fixed library of divisors is imposed: the outer range grows with n. -/
theorem prefix_mass_eq_sum_divisor_incidences {n K : ℕ} (hK : K < n) :
    prefixMass n K = ∑ d ∈ range n, (divisorIncidences n K d).card := by
  have hsubset (i : ℕ) (hi : i ∈ range K) :
      (n - (i + 1)).divisors ⊆ range n := by
    intro d hd
    have hiK := mem_range.mp hi
    have hdm := Nat.divisor_le hd
    exact mem_range.mpr (by omega)
  calc
    prefixMass n K =
        ∑ i ∈ range K, ∑ d ∈ range n,
          if d ∈ (n - (i + 1)).divisors then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      exact card_eq_sum_ite (hsubset i hi)
    _ = ∑ d ∈ range n, ∑ i ∈ range K,
          if d ∈ (n - (i + 1)).divisors then 1 else 0 := sum_comm
    _ = ∑ d ∈ range n, (divisorIncidences n K d).card := by
      apply sum_congr rfl
      intro d hd
      simp [divisorIncidences]

/-- The incidences counted above have the expected divisibility meaning.
Because K<n, all the represented predecessors are positive. -/
theorem mem_divisorIncidences_iff {n K d i : ℕ} (hK : K < n) :
    i ∈ divisorIncidences n K d ↔ i < K ∧ d ∣ n - (i + 1) := by
  simp only [divisorIncidences, mem_filter, mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨hi, hd, hm⟩
    exact ⟨hi, hd⟩
  · rintro ⟨hi, hd⟩
    exact ⟨hi, hd, by omega⟩

/-- An eventual analytic excess theorem, together with finite exclusions,
would rule out the full existential budget statement. The difficult eventual
claim is an explicit premise. It is not proved or assumed as an axiom here. -/
theorem no_good_endpoint_of_eventual_mass_excess (B : ℕ)
    (hfinite : ∀ n : ℕ, 24 < n → n ≤ B → ¬ Good n)
    (heventual : ∀ n : ℕ, B < n →
      ∃ K : ℕ, 0 < K ∧ K < n ∧ K * (K + 5) < 2 * prefixMass n K) :
    ¬ ∃ n : ℕ, 24 < n ∧ Good n := by
  rintro ⟨n, hn, hgood⟩
  by_cases hnB : n ≤ B
  · exact hfinite n hn hnB hgood
  · obtain ⟨K, hKpos, hK, hexcess⟩ := heventual n (by omega)
    exact not_good_of_prefix_mass_excess hK hexcess hgood

/-- A mass excess is sufficient but not equivalent to failure of Good:
60 fails at predecessor56, but none of its initial mass sums violates its
corresponding summed budget. -/
theorem failure_without_any_prefix_mass_excess :
    ¬ Good 60 ∧ ∀ K : Fin 60,
      2 * prefixMass 60 (K : ℕ) ≤ (K : ℕ) * ((K : ℕ) + 5) := by
  unfold Good prefixMass
  decide

end Erdos647DivisorMass

#print axioms Erdos647DivisorMass.good_prefix_mass_le
#print axioms Erdos647DivisorMass.prefix_mass_eq_sum_divisor_incidences
#print axioms Erdos647DivisorMass.no_good_endpoint_of_eventual_mass_excess
#print axioms Erdos647DivisorMass.failure_without_any_prefix_mass_excess
