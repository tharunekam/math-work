import SevenInitialHigh
import SevenInitialFixed
import SevenPartition
import SevenHighStrong
import SevenFixedStrong

/-!
Conditional assembly for the exact exponent-seven residual statement.
The copied statement below retains every hypothesis of the upstream H2.
This file supplies no full certificates: its four explicit checked-certificate
hypotheses are still open obligations. There is no claimed catalog solution.
-/

namespace MathFleet.W43

def ExactResidualStatement : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    padicValNat 2 n ≤ A

theorem bounded_of_initial_contradictions
    (noHigh : ∀ (P : Finset ℕ) (m : ℕ), SevenHigh.Ctx P m →
      SevenHigh.St P [23, 137, 547] [3] 3 → False)
    (noFive : ∀ (P : Finset ℕ) (m : ℕ), SevenFixed.Ctx (anchor := 5) P m →
      SevenFixed.St P [5, 23, 137, 547] [3] 3 → False)
    (noSeventeen : ∀ (P : Finset ℕ) (m : ℕ), SevenFixed.Ctx (anchor := 17) P m →
      SevenFixed.St P [17, 23, 137, 547] [3] 3 → False)
    (no257 : ∀ (P : Finset ℕ) (m : ℕ), SevenFixed.Ctx (anchor := 257) P m →
      SevenFixed.St P [11, 43, 257, 23, 137, 547] [3] 3 → False) :
    ExactResidualStatement := by
  refine ⟨261, ?_⟩
  intro n hn hS he hm hs hf _hodd
  exfalso
  have hm256 : 256 ≤ padicValNat 2 n := by omega
  rcases binary_partition (padicValNat 2 n) hs hf with h1 | h2 | h3 | h4 | h5
  · obtain ⟨P, C, st⟩ := SevenHigh.initial_cases hn hS he hm256 (Or.inr h1)
    exact noHigh P _ C st
  · obtain ⟨P, C, st⟩ := SevenFixed.initial1 hn hS he hm256 h2
    exact noFive P _ C st
  · obtain ⟨P, C, st⟩ := SevenFixed.initial2 hn hS he hm256 h3
    exact noSeventeen P _ C st
  · obtain ⟨P, C, st⟩ := SevenFixed.initial3 hn hS he hm256 h4
    exact no257 P _ C st
  · obtain ⟨P, C, st⟩ := SevenHigh.initial_cases hn hS he hm256 (Or.inl h5)
    exact noHigh P _ C st

theorem checked_certificates_suffice
    (fHigh fFive fSeventeen f257 : ℕ)
    (cHigh : SevenHigh.SharpCert)
    (cFive cSeventeen c257 : SevenFixed.SharpCert)
    (hHigh : SevenHighStrong.sharpCheck [] fHigh [23, 137, 547] 3 cHigh = true)
    (hFive : SevenFixedStrong.sharpCheck (anchor := 5) [] fFive
      [5, 23, 137, 547] 3 cFive = true)
    (hSeventeen : SevenFixedStrong.sharpCheck (anchor := 17) [] fSeventeen
      [17, 23, 137, 547] 3 cSeventeen = true)
    (h257 : SevenFixedStrong.sharpCheck (anchor := 257) [] f257
      [11, 43, 257, 23, 137, 547] 3 c257 = true) :
    ExactResidualStatement := by
  apply bounded_of_initial_contradictions
  · intro P m C st
    exact SevenHighStrong.sharpSound C [] (by intro X N hmem; simp at hmem)
      fHigh _ _ cHigh hHigh st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem)
      fFive _ _ cFive hFive st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem)
      fSeventeen _ _ cSeventeen hSeventeen st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem)
      f257 _ _ c257 h257 st

end MathFleet.W43

#print axioms MathFleet.W43.checked_certificates_suffice
