import W34HallCharacters

/-!
# Vanishing for every character of odd order supported on primes of the set size

The induction uses a coprime splitting of an annihilator, so it does not
require that the chosen annihilator equal the exact character order.
-/

namespace W34HallInduction

open W34GroupSigned W34GroupFourier W34HallCharacters

theorem split_coprime_annihilator {V : Type*} [AddCommGroup V] {x : V}
    {u v : ℕ} (hc : u.Coprime v) (hx : (u*v) • x = 0) :
    ∃ a b : V, a+b=x ∧ u • a=0 ∧ v • b=0 := by
  let a : V := v • (u.gcdB v • x)
  let b : V := u • (u.gcdA v • x)
  have bez := Nat.gcd_eq_gcd_ab u v
  rw [show u.gcd v = 1 from hc, Nat.cast_one] at bez
  refine ⟨a,b,?_,?_,?_⟩
  · calc
      a+b = ((u:ℤ)*u.gcdA v + (v:ℤ)*u.gcdB v) • x := by
        simp only [a,b,add_smul,mul_smul,natCast_zsmul]
        exact add_comm _ _
      _ = x := by rw [← bez, one_smul]
  · change u • (v • (u.gcdB v • x)) = 0
    rw [← mul_smul, smul_comm (u*v) (u.gcdB v), hx, smul_zero]
  · change v • (u • (u.gcdA v • x)) = 0
    rw [← mul_smul, Nat.mul_comm v u, smul_comm (u*v) (u.gcdA v), hx, smul_zero]

theorem double_ne_zero_of_odd_annihilator {V : Type*} [AddCommGroup V] {x : V}
    {n : ℕ} (hn : ¬2 ∣ n) (h : n • x = 0) (hx : x ≠ 0) : x+x ≠ 0 := by
  intro hh
  have h2 : 2 • x = 0 := by simpa only [two_nsmul] using hh
  have hdiv := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2)
    (addOrderOf_dvd_of_nsmul_eq_zero h)
  have hc : Nat.gcd 2 n = 1 := Nat.prime_two.coprime_iff_not_dvd.mpr hn
  rw [hc] at hdiv
  exact hx (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hdiv))

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem amplitude_vanish_of_smooth_annihilator {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A = Finset.univ) (n : ℕ) (hn : 0 < n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 ∧ p ∣ A.card)
    (χ : AddChar G ℂ) (hann : n • χ = 0) (hχ : χ ≠ 0) : amplitude A χ = 0 := by
  induction n using Nat.strong_induction_on generalizing χ with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      exact (hχ (by simpa only [one_smul] using hann)).elim
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨e,q,hpq,hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hqd : q ∣ n := ⟨p^e, by simpa only [Nat.mul_comm q] using hfac⟩
    have hq : 0 < q := by
      by_contra! hz
      have hq0 : q=0 := by omega
      rw [hq0, mul_zero] at hfac
      omega
    have hql : q < n := lt_of_le_of_ne (Nat.le_of_dvd hn hqd)
      (fun he => hpq (he.symm ▸ hpn))
    have hqs (r : ℕ) (hr : r.Prime) (hrq : r ∣ q) := hs r hr (hrq.trans hqd)
    have h2q : ¬ 2 ∣ q := fun hd => (hqs 2 Nat.prime_two hd).1 rfl
    have hc : (p^e).Coprime q := Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hpq)
    obtain ⟨α,β,hab,ha,hb⟩ := split_coprime_annihilator hc (hfac ▸ hann)
    have hβ : β=0 ∨ (amplitude A β=0 ∧ amplitude A (β+β)=0) := by
      by_cases hb0 : β=0
      · exact Or.inl hb0
      · apply Or.inr
        refine ⟨ih q hql hq hqs β hb hb0, ?_⟩
        exact ih q hql hq hqs (β+β) (by rw [smul_add,hb,zero_add])
          (double_ne_zero_of_odd_annihilator h2q hb hb0)
    let _ : Fact p.Prime := ⟨hp⟩
    rw [← hab]
    exact amplitude_vanish_of_prime_twist hB3 hS (hs p hp hpn).1 (hs p hp hpn).2 ha
      (hab.symm ▸ hχ) hβ

theorem amplitude_vanish_of_odd_divisor {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A = Finset.univ) {n : ℕ} (hn : 0<n)
    (hodd : ¬ 2 ∣ n) (hd : n ∣ A.card)
    (χ : AddChar G ℂ) (hann : n • χ=0) (hχ : χ≠0) : amplitude A χ=0 := by
  refine amplitude_vanish_of_smooth_annihilator hB3 hS n hn ?_ χ hann hχ
  intro p _ hpn
  exact ⟨fun he => hodd (he ▸ hpn), hpn.trans hd⟩

end W34HallInduction
