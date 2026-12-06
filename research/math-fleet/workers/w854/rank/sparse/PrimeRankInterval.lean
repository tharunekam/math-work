import CompactDonor

/-! Bound an earlier strict prime rank from a later anchor and two counts for one sieve. -/

namespace W854.SparseRanks
open Finset

theorem interval_le_sieve {k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hab : a ≤ b) :
    Nat.primeCounting' b + H2SegT.Fc k (a / 2) ≤
      Nat.primeCounting' a + H2SegT.Fc k (b / 2) := by
  classical
  let S (n : ℕ) := (Finset.Icc 1 (n-1)).filter (fun x => ∀ d < k, 2 ≤ d → ¬d ∣ x)
  have memS {n x : ℕ} : x ∈ S n ↔
      (1 ≤ x ∧ x ≤ n-1) ∧ (∀ d < k, 2 ≤ d → ¬d ∣ x) := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
  have cardS (n : ℕ) (hn : 0 < n) : (S n).card = H2SegT.Fc k (n / 2) := by
    change H2Phi.Φ (n-1) k = _
    have restore : n-1+1 = n := by omega
    rw [H2SegT.phi_Fc hk, restore]
  have ss : S a ⊆ S b := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := memS.mp hx
    exact memS.mpr ⟨⟨h1, by omega⟩, h3⟩
  have pp : Nat.primesBelow a ⊆ Nat.primesBelow b := Nat.primesBelow_mono hab
  have difference : Nat.primesBelow b \ Nat.primesBelow a ⊆ S b \ S a := by
    intro x hx
    obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxb, hp⟩ := Nat.mem_primesBelow.mp hb
    have hax : a ≤ x := by
      by_contra h
      exact ha (Nat.mem_primesBelow.mpr ⟨by omega, hp⟩)
    apply Finset.mem_sdiff.mpr
    constructor
    · refine memS.mpr ⟨⟨hp.one_lt.le, by omega⟩, ?_⟩
      intro d hd hd2 hdiv
      rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
    · intro h
      have upper := (memS.mp h).1.2
      omega
  have bound := Finset.card_le_card difference
  rw [Finset.card_sdiff_of_subset pp, Finset.card_sdiff_of_subset ss,
    Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_card_eq_primeCounting',
    cardS b (by omega), cardS a (by omega)] at bound
  have sieveMono := Finset.card_le_card ss
  rw [cardS a (by omega), cardS b (by omega)] at sieveMono
  have primeMono := Nat.monotone_primeCounting' hab
  omega

theorem lower_from_anchor {k a b lower left right : ℕ}
    (hk : 3 ≤ k) (hka : k ≤ a) (hab : a ≤ b) (rank : lower ≤ Nat.primeCounting' b)
    (ha : H2SegT.Fc k (a / 2) = left) (hb : H2SegT.Fc k (b / 2) = right) :
    lower - (right - left) ≤ Nat.primeCounting' a := by
  have bound := interval_le_sieve hk hka hab
  rw [ha, hb] at bound
  omega

end W854.SparseRanks
