import Mathlib

namespace MathFleet.W28.PrimeRatios

private def num (s : Finset ℕ) : ℕ := ∏ q ∈ s, (q - 1)
private def den (s : Finset ℕ) : ℕ := ∏ q ∈ s, q

private theorem top_mem {P : ℕ} (s t : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≤ P) (ht : ∀ q ∈ t, Nat.Prime q ∧ q ≤ P)
    (he : num s * den t = num t * den s) (hP : P ∈ s) : P ∈ t := by
  classical
  by_contra hn
  have prime := (hs P hP).1
  have hden : P ∣ den s := by
    refine ⟨∏ q ∈ s.erase P, q, ?_⟩
    exact (s.mul_prod_erase (fun q : ℕ => q) hP).symm
  have hdiv : P ∣ num t * den s := by
    obtain ⟨k, hk⟩ := hden
    refine ⟨num t * k, ?_⟩
    rw [hk]
    ring
  rw [← he] at hdiv
  have hn1 : ¬ P ∣ num s := by
    apply prime.prime.not_dvd_finsetProd
    intro q hq hd
    have hq2 := (hs q hq).1.two_le
    have hqP := (hs q hq).2
    have hle := Nat.le_of_dvd (show 0 < q - 1 by omega) hd
    omega
  have hn2 : ¬ P ∣ den t := by
    apply prime.prime.not_dvd_finsetProd
    intro q hq hd
    have heq := (Nat.prime_dvd_prime_iff_eq prime (ht q hq).1).mp hd
    exact hn (heq.symm ▸ hq)
  exact (prime.not_dvd_mul hn1 hn2) hdiv

private theorem erase_cross {P : ℕ} (s t : Finset ℕ) (hp : Nat.Prime P)
    (hs : P ∈ s) (ht : P ∈ t) (he : num s * den t = num t * den s) :
    num (s.erase P) * den (t.erase P) = num (t.erase P) * den (s.erase P) := by
  have ns : num s = (P-1) * num (s.erase P) := (s.mul_prod_erase _ hs).symm
  have nt : num t = (P-1) * num (t.erase P) := (t.mul_prod_erase _ ht).symm
  have ds : den s = P * den (s.erase P) := (s.mul_prod_erase _ hs).symm
  have dt : den t = P * den (t.erase P) := (t.mul_prod_erase _ ht).symm
  rw [ns, nt, ds, dt] at he
  have htwo := hp.two_le
  have hpos : 0 < (P-1)*P := Nat.mul_pos (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (P-1)*P*(num (s.erase P)*den (t.erase P)) =
        ((P-1)*num (s.erase P))*(P*den (t.erase P)) := by ring
    _ = ((P-1)*num (t.erase P))*(P*den (s.erase P)) := he
    _ = (P-1)*P*(num (t.erase P)*den (s.erase P)) := by ring

/-- Equality of the Euler products determines every prime mark. -/
theorem squarefree_euler_ratios_injective
    (M : ℕ) (s t : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ q ≤ M) (ht : ∀ q ∈ t, Nat.Prime q ∧ q ≤ M)
    (he : (∏ q ∈ s, (q-1)) * (∏ q ∈ t, q) = (∏ q ∈ t, (q-1)) * (∏ q ∈ s, q)) :
    s = t := by
  classical
  change num s * den t = num t * den s at he
  induction M generalizing s t with
  | zero =>
    ext q
    constructor
    · intro h
      have h1 := (hs q h).1.two_le
      have h2 := (hs q h).2
      omega
    · intro h
      have h1 := (ht q h).1.two_le
      have h2 := (ht q h).2
      omega
  | succ M ih =>
    have same : M+1 ∈ s ↔ M+1 ∈ t :=
      ⟨top_mem s t hs ht he, top_mem t s ht hs he.symm⟩
    have smaller (u : Finset ℕ) (hu : ∀ q ∈ u, Nat.Prime q ∧ q ≤ M+1) :
        ∀ q ∈ u.erase (M+1), Nat.Prime q ∧ q ≤ M := by
      intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      obtain ⟨prime, hle⟩ := hu q hmem
      exact ⟨prime, by omega⟩
    have er : num (s.erase (M+1)) * den (t.erase (M+1)) =
        num (t.erase (M+1)) * den (s.erase (M+1)) := by
      by_cases h : M+1 ∈ s
      · exact erase_cross s t (hs _ h).1 h (same.mp h) he
      · simpa [Finset.erase_eq_of_notMem h, Finset.erase_eq_of_notMem (mt same.mpr h)] using he
    have eqst := ih (s.erase (M+1)) (t.erase (M+1)) (smaller s hs) (smaller t ht) er
    ext q
    by_cases h : q = M+1
    · subst q
      exact same
    · simpa [Finset.mem_erase, h] using (Finset.ext_iff.mp eqst q)

end MathFleet.W28.PrimeRatios


namespace MathFleet.W28.PrimeRatios

/-- Every odd prime in the support contributes a factor of two to its Euler numerator. -/
private theorem parity_dvd_numerator (s : Finset ℕ) (k : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hk : k ≤ (s.erase 2).card) :
    2 ^ k ∣ ∏ p ∈ s, (p - 1) := by
  classical
  have hparts : (∏ _p ∈ s.erase 2, (2 : ℕ)) ∣ ∏ p ∈ s.erase 2, (p - 1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    exact even_iff_two_dvd.mp ((hs p hm).even_sub_one hne)
  have hfull : (∏ p ∈ s.erase 2, (p - 1)) = ∏ p ∈ s, (p - 1) := by
    by_cases h : 2 ∈ s
    · simpa using s.mul_prod_erase (fun p : ℕ => p - 1) h
    · rw [Finset.erase_eq_of_notMem h]
  rw [Finset.prod_const, hfull] at hparts
  apply dvd_trans _ hparts
  refine ⟨2 ^ ((s.erase 2).card - k), ?_⟩
  have hsum : k + ((s.erase 2).card - k) = (s.erase 2).card := by omega
  rw [← pow_add, hsum]

private theorem cross_gap (m a b c d : ℕ) (hm : 0 < m)
    (ha : m ∣ a) (hc : m ∣ c) (h : a * d < c * b) :
    m + a * d ≤ c * b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hc
  rw [Nat.mul_assoc, Nat.mul_assoc] at h
  have hs : u * d < v * b := (Nat.mul_lt_mul_left hm).mp h
  calc
    m + m * u * d = m * (u * d + 1) := by ring
    _ ≤ m * (v * b) := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hs)
    _ = m * v * b := by ring

/-- Distinct prime supports have separated Euler cross-products. The common
power of two counts the smaller number of odd primes in either support.
Applying this to the two complements of parents in a common primorial gives
the integer separation used in the omitted-primorial successor estimate. -/
theorem complement_euler_determinant_gap
    (M : ℕ) (s t : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ M)
    (ht : ∀ p ∈ t, Nat.Prime p ∧ p ≤ M)
    (hne : s ≠ t) :
    let gap : ℕ := 2 ^ min (s.erase 2).card (t.erase 2).card
    let left : ℕ := (∏ p ∈ s, (p - 1)) * (∏ p ∈ t, p)
    let right : ℕ := (∏ p ∈ t, (p - 1)) * (∏ p ∈ s, p)
    gap + left ≤ right ∨ gap + right ≤ left := by
  dsimp only
  have hne' : (∏ p ∈ s, (p - 1)) * (∏ p ∈ t, p) ≠
      (∏ p ∈ t, (p - 1)) * (∏ p ∈ s, p) :=
    fun he => hne (squarefree_euler_ratios_injective M s t hs ht he)
  let k := min (s.erase 2).card (t.erase 2).card
  have hpos : 0 < (2 : ℕ) ^ k := by positivity
  have hds := parity_dvd_numerator s k (fun p hp => (hs p hp).1) (min_le_left _ _)
  have hdt := parity_dvd_numerator t k (fun p hp => (ht p hp).1) (min_le_right _ _)
  rcases lt_or_gt_of_ne hne' with h | h
  · exact Or.inl (cross_gap (2 ^ k) _ _ _ _ hpos hds hdt h)
  · exact Or.inr (cross_gap (2 ^ k) _ _ _ _ hpos hdt hds h)

end MathFleet.W28.PrimeRatios
