import ResidualCatalog

set_option autoImplicit false
namespace A154258.ResidueCertificate
open Nat A154258.Five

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
  have toOdd (y : Nat) (h : y % 2 = 1) : Odd y := ⟨y / 2, by omega⟩
  exact ⟨⟨_, _, a, b, parity.imp (toOdd _) (toOdd _), value⟩, limit, size, toOdd _ modTwo⟩

theorem candidateConclusion_mono {k small big n : Nat} (le : small ≤ big)
    (h : CandidateConclusion k small n) : CandidateConclusion k big n := by
  obtain ⟨w, entries, pairs⟩ := h
  refine ⟨w, ?_, pairs⟩
  intro i
  obtain ⟨eligible, bound, pos, odd⟩ := entries i
  exact ⟨eligible, Nat.le_trans bound le, pos, odd⟩

end A154258.ResidueCertificate
