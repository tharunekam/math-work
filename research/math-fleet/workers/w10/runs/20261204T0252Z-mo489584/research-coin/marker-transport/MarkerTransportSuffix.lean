/- Append to w05's archived MarkerRay.lean. -/
namespace OMA.CoinPredecessor489584

open OMA.S_mo_489584 OMA.CoinMaximum489584

/-- A shortest length can increase by only one upon adjoining a coin. If it
does increase, the new optimum is the old multiset with that coin adjoined. -/
theorem optimum_eq_cons_of_rise {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {x Q : ℕ} (hQ : Q ∈ S) (hrise : (R x).card < (R (x+Q)).card) :
    R (x+Q) = Q ::ₘ R x := by
  have hrep : IsRep S (x+Q) (Q ::ₘ R x) := by
    simpa only [Nat.add_comm Q x] using cons_rep hQ (hR x).1
  symm
  apply eq_of_first_failure hu (hR (x+Q)) hrise hrep
  simp only [Multiset.card_cons, le_refl]

/-- If any denomination above the scale changes multiplicity, the whole ray
is bounded by the rank at its predecessor. No assumption is made about the
next rank. -/
theorem rank_ray_of_large_count_change {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (x Q q : ℕ) (hQ : 0 < Q) (hq : 1 ≤ q) (hfx : (R x).card = q)
    (hpows : ∀ i ≤ q, 2^i * Q ∈ S) (hx : 2^q * Q ≤ x)
    (hchange : ∃ c, 2^q * Q < c ∧ (R (x+Q)).count c ≠ (R x).count c) :
    ∀ t : ℕ, (R (x+Q+t*Q)).card ≤ q := by
  apply rank_step_ray_of_large_count_change hu R hR x Q q hQ hq hfx hpows hx hchange
  by_contra! hrise
  obtain ⟨c, hc, hcount⟩ := hchange
  have hQmem : Q ∈ S := by simpa using hpows 0 (Nat.zero_le q)
  have hQle : Q ≤ 2^q * Q := by
    have hpow : 1 ≤ (2 : ℕ)^q := Nat.pow_pos (by decide)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right Q hpow
  have hne : c ≠ Q := by omega
  have heq := optimum_eq_cons_of_rise hu R hR hQmem (by omega : (R x).card < (R (x+Q)).card)
  apply hcount
  rw [heq, Multiset.count_cons_of_ne hne]

/-- A single later higher rank protects every large denomination's multiplicity
on the initial binary step of the ray. -/
theorem large_count_eq_of_later_higher_rank {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (x Q q : ℕ) (hQ : 0 < Q) (hq : 1 ≤ q) (hfx : (R x).card = q)
    (hpows : ∀ i ≤ q, 2^i * Q ∈ S) (hx : 2^q * Q ≤ x)
    (hlater : ∃ t : ℕ, q < (R (x+Q+t*Q)).card) :
    ∀ c : ℕ, 2^q * Q < c → (R (x+Q)).count c = (R x).count c := by
  intro c hc
  by_contra hne
  obtain ⟨t, ht⟩ := hlater
  exact (Nat.not_le_of_lt ht) (rank_ray_of_large_count_change hu R hR x Q q
    hQ hq hfx hpows hx ⟨c, hc, hne⟩ t)

end OMA.CoinPredecessor489584
