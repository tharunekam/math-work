import FormalConjectures.ErdosProblems.«1191»
import Mathlib.Data.Nat.Nth
import W69Density
import W69RankConverse

/-! # Dyadic-rank formulation of the critical Sidon density conjecture -/

namespace W69Equivalence

/-- The exact upstream conjecture is equivalent to unbounded growth of the
dyadic-rank marks relative to rank squared times log rank. -/
theorem root_iff_dyadic_rank_escape :
    (type_of% @Erdos1191.erdos_1191.parts.i) ↔
      ∀ a : ℕ → ℕ, StrictMono a → IsSidon (Set.range a) →
        ∀ d N : ℕ, 0 < d → ∃ k ≥ N, d * k * (2 ^ k) ^ 2 < a (2 ^ k) := by
  constructor
  · intro root a ha hsid
    apply W69RankConverse.escaping_dyadic_marks_of_liminf_zero a ha
    exact root (Set.range a) (Set.infinite_range_of_injective ha.injective) hsid
  · intro escape A hA hsid
    let a := Nat.nth (fun n => n ∈ A)
    have ha : StrictMono a := Nat.nth_strictMono (p := fun n => n ∈ A) hA
    have hRange : Set.range a = A := Nat.range_nth_of_infinite (p := fun n => n ∈ A) hA
    have hseq : IsSidon (Set.range a) := hRange.symm ▸ hsid
    simpa only [hRange] using
      W69Density.liminf_zero_of_escaping_dyadic_marks a ha (escape a ha hseq)

end W69Equivalence
