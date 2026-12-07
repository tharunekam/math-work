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


private theorem two_power_coprime_cancellation (s : Finset ℕ) (k : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2) :
    (2 ^ k).Coprime (Nat.gcd (num s) (den s)) := by
  have hd : ¬ 2 ∣ den s := by
    apply Nat.prime_two.prime.not_dvd_finsetProd
    intro p hmem hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs p hmem).1).mp hdiv
    exact (hs p hmem).2 heq.symm
  have hc : Nat.Coprime 2 (Nat.gcd (num s) (den s)) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hd (dvd_trans h (Nat.gcd_dvd_right _ _)))
  exact hc.pow_left k

private theorem scaled_cross_multiple (m g₁ g₂ n d : ℕ)
    (hn : m * g₁ ∣ n) (hd : g₂ ∣ d) : m * g₁ * g₂ ∣ n * d := by
  obtain ⟨a, rfl⟩ := hn
  obtain ⟨b, rfl⟩ := hd
  exact ⟨a * b, by ring⟩

private theorem pair_gap_of_common_factor (K u v : ℕ) (hu : K ∣ u) (hv : K ∣ v)
    (hne : u ≠ v) : K + u ≤ v ∨ K + v ≤ u := by
  by_cases hzero : K = 0
  · subst K
    simpa using (le_total u v)
  have hpos : 0 < K := Nat.pos_of_ne_zero hzero
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have hlt := (Nat.mul_lt_mul_left hpos).mp h
    have hle := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hlt)
    simpa [Nat.mul_succ, Nat.add_comm] using hle
  · right
    have hlt := (Nat.mul_lt_mul_left hpos).mp h
    have hle := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hlt)
    simpa [Nat.mul_succ, Nat.add_comm] using hle

/-- The determinant gap for two odd squarefree Euler products retains the
common 2-adic factor and both internal numerator-denominator cancellations. -/
theorem odd_support_cancelled_determinant_gap
    (P : ℕ) (s t : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2 ∧ p ≤ P)
    (ht : ∀ p ∈ t, Nat.Prime p ∧ p ≠ 2 ∧ p ≤ P) (hne : s ≠ t) :
    let ns := ∏ p ∈ s, (p - 1)
    let ds := ∏ p ∈ s, p
    let nt := ∏ p ∈ t, (p - 1)
    let dt := ∏ p ∈ t, p
    let gap := 2 ^ min s.card t.card * Nat.gcd ns ds * Nat.gcd nt dt
    gap + ns * dt ≤ nt * ds ∨ gap + nt * ds ≤ ns * dt := by
  classical
  let k := min s.card t.card
  let gs := Nat.gcd (num s) (den s)
  let gt := Nat.gcd (num t) (den t)
  let m := (2 : ℕ) ^ k
  change m * gs * gt + num s * den t ≤ num t * den s ∨
      m * gs * gt + num t * den s ≤ num s * den t
  have hps : 2 ∉ s := fun h => (hs 2 h).2.1 rfl
  have hpt : 2 ∉ t := fun h => (ht 2 h).2.1 rfl
  have hms : m ∣ num s := parity_dvd_numerator s k (fun p hp => (hs p hp).1)
    (by simpa [Finset.erase_eq_of_notMem hps] using (min_le_left s.card t.card))
  have hmt : m ∣ num t := parity_dvd_numerator t k (fun p hp => (ht p hp).1)
    (by simpa [Finset.erase_eq_of_notMem hpt] using (min_le_right s.card t.card))
  have hcs : Nat.Coprime m gs := two_power_coprime_cancellation s k
    (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩)
  have hct : Nat.Coprime m gt := two_power_coprime_cancellation t k
    (fun p hp => ⟨(ht p hp).1, (ht p hp).2.1⟩)
  have hns := hcs.mul_dvd_of_dvd_of_dvd hms (Nat.gcd_dvd_left (num s) (den s))
  have hnt := hct.mul_dvd_of_dvd_of_dvd hmt (Nat.gcd_dvd_left (num t) (den t))
  apply pair_gap_of_common_factor
  · exact scaled_cross_multiple m gs gt _ _ hns (Nat.gcd_dvd_right (num t) (den t))
  · have hd := scaled_cross_multiple m gt gs _ _ hnt (Nat.gcd_dvd_right (num s) (den s))
    have hperm : m * gs * gt = m * gt * gs := by ring
    rw [hperm]
    exact hd
  · intro he
    exact hne (squarefree_euler_ratios_injective P s t
      (fun p hp => ⟨(hs p hp).1, (hs p hp).2.2⟩)
      (fun p hp => ⟨(ht p hp).1, (ht p hp).2.2⟩) he)

end MathFleet.W28.PrimeRatios
