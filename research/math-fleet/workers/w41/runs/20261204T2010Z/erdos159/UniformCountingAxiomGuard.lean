import C4UniformCounting

/-! Full exact-type guard and axiom report for the uniform support identity. -/

open Erdos159Research
open scoped BigOperators

universe u v

example {α : Type u} {β : Type v} [DecidableEq α]
    (I : Finset α) (B : Finset β) (S : β → Finset α) (r t : ℕ)
    (hsub : ∀ b ∈ B, S b ⊆ I)
    (hsize : ∀ b ∈ B, (S b).card = r)
    (hrt : r ≤ t) :
    (∑ T ∈ I.powersetCard t, (B.filter (fun b => S b ⊆ T)).card) =
      B.card * Nat.choose (I.card - r) (t - r) :=
  sum_uniform_supported_card I B S r t hsub hsize hrt

#print axioms Erdos159Research.sum_uniform_supported_card
