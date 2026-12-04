import C4UniformCounting

/-!
# Averaging a local exchange inequality over uniform anchor subsets

This is an exact finite counting lemma. The local inequality is an explicit
hypothesis; a graph application must prove it using the endpoint-deletion and
maximum-independent-set exchange lemmas and identify both eligible families.
No fixed power improvement or root solution is asserted here.
-/

namespace Erdos159Research

open Finset
open scoped BigOperators

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} [DecidableEq α]

/-- Average a pointwise eligible-family bound using exact uniform-support counts. -/
theorem averaged_uniform_support_bound
    (I : Finset α) (B : Finset β) (E : Finset γ)
    (S : β → Finset α) (U : γ → Finset α) (r s t : ℕ)
    (hSsub : ∀ b ∈ B, S b ⊆ I)
    (hSsize : ∀ b ∈ B, (S b).card = r)
    (hUsub : ∀ e ∈ E, U e ⊆ I)
    (hUsize : ∀ e ∈ E, (U e).card = s)
    (hrt : r ≤ t) (hst : s ≤ t)
    (hlocal : ∀ T ∈ I.powersetCard t,
      (B.filter (fun b => S b ⊆ T)).card ≤
        T.card + (E.filter (fun e => U e ⊆ T)).card) :
    B.card * Nat.choose (I.card - r) (t - r) ≤
      t * Nat.choose I.card t + E.card * Nat.choose (I.card - s) (t - s) := by
  classical
  have hsum :
      (∑ T ∈ I.powersetCard t, (B.filter (fun b => S b ⊆ T)).card) ≤
        ∑ T ∈ I.powersetCard t,
          (T.card + (E.filter (fun e => U e ⊆ T)).card) :=
    Finset.sum_le_sum hlocal
  have hcard : (∑ T ∈ I.powersetCard t, T.card) = t * Nat.choose I.card t := by
    calc
      (∑ T ∈ I.powersetCard t, T.card) = ∑ _T ∈ I.powersetCard t, t := by
        apply Finset.sum_congr rfl
        intro T hT
        exact (Finset.mem_powersetCard.mp hT).2
      _ = t * Nat.choose I.card t := by simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib] at hsum
  rw [sum_uniform_supported_card I B S r t hSsub hSsize hrt,
    hcard, sum_uniform_supported_card I E U s t hUsub hUsize hst] at hsum
  exact hsum

end Erdos159Research
