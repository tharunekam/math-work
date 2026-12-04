import WitnessLower

namespace HouZengCertificate

open OMA.S_oeis_a154404

theorem witnessAt_of_fast {n p s t : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (hslo : 2 ≤ s) (hshi : s ≤ n + 1) (htlo : 1 ≤ t) (hthi : t ≤ n)
    (hsum : p + Nat.fastFib s + catalanValue t = n) : WitnessAt n (p, s, t) := by
  refine ⟨hp, ho, hslo, hshi, htlo, hthi, ?_⟩
  change p + Nat.fib s + catalan t = n
  simpa only [Nat.fastFib_eq, catalanValue_eq] using hsum

attribute [local irreducible] OMA.S_oeis_a154404.a

theorem count_ge_of_card_witnesses {n k : ℕ} (hits : Finset (ℕ × ℕ × ℕ))
    (hc : hits.card = k) (valid : ∀ x ∈ hits, WitnessAt n x) : k ≤ a n :=
  hc.symm.le.trans (count_ge_witnesses n hits valid)

end HouZengCertificate
