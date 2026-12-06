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
