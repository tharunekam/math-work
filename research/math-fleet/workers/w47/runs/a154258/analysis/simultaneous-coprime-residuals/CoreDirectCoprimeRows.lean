module

prelude
public import CoreCandidateCatalog
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core
open Nat
abbrev DirectFacts (k limit n : Nat) (s : Fin k → CandidateStamp) :=
  (∀ i, 2 ≤ (s i).2.1 ∧ 2 ≤ (s i).2.2 ∧
    (fib (s i).2.1 % 2 = 1 ∨ fib (s i).2.2 % 2 = 1) ∧
    fib (s i).2.1 + fib (s i).2.2 ^ 2 = (s i).1 ∧ (s i).1 ≤ limit ∧
    3 ≤ n - (s i).1 ∧ (n - (s i).1) % 2 = 1) ∧
  (∀ i j, i < j → (s i).1 < (s j).1 ∧ Coprime (n - (s i).1) (n - (s j).1))

theorem conclusion_of_direct {k limit n : Nat} (s : Fin k → CandidateStamp)
    (facts : DirectFacts k limit n s) : CandidateConclusion k limit n := by
  obtain ⟨entries, pairs⟩ := facts
  refine ⟨fun i => (s i).1, ?_, pairs⟩
  intro i
  obtain ⟨a, b, parity, value, limit, size, modTwo⟩ := entries i
  exact ⟨⟨_, _, a, b, parity, value⟩, limit, size, modTwo⟩

theorem candidateConclusion_mono {k small big n : Nat} (le : small ≤ big)
    (h : CandidateConclusion k small n) : CandidateConclusion k big n := by
  obtain ⟨w, entries, pairs⟩ := h
  refine ⟨w, ?_, pairs⟩
  intro i
  obtain ⟨eligible, bound, pos, odd⟩ := entries i
  exact ⟨eligible, Nat.le_trans bound le, pos, odd⟩

#print axioms conclusion_of_direct
end A154258.ResidueCertificate.Core
