import C4UniformAveraging

open Erdos159Research
open scoped BigOperators

universe u v w

example {α : Type u} {β : Type v} {γ : Type w} [DecidableEq α]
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
      t * Nat.choose I.card t + E.card * Nat.choose (I.card - s) (t - s) :=
  averaged_uniform_support_bound I B E S U r s t hSsub hSsize hUsub hUsize hrt hst hlocal

#print axioms Erdos159Research.averaged_uniform_support_bound
