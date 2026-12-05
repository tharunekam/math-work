import W34TwoPrimary
import W34HallInduction

/-!
# Vanishing through arbitrary quotient orders dividing a four-divisible set size

Strip odd prime-power factors of the character annihilator. A pure power
of two is handled by the integral divisibility recurrence.
-/

namespace W34HallMixed

open W34GroupSigned W34GroupFourier W34HallCharacters W34HallInduction W34TwoPrimary

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem amplitude_vanish_of_divisor_of_four_dvd {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A = Finset.univ) (h4 : 4 ∣ A.card) (n : ℕ) (hn : 0<n)
    (hd : n ∣ A.card) (χ : AddChar G ℂ) (hann : n • χ=0) (hχ : χ≠0) :
    amplitude A χ=0 := by
  induction n using Nat.strong_induction_on generalizing χ with
  | h n ih =>
    obtain ⟨s,r,h2r,h2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
    by_cases hr : r=1
    · rw [hr,mul_one] at h2
      exact amplitude_vanish_of_two_power hB3 hS h4 s (h2 ▸ hd) χ (h2 ▸ hann) hχ
    obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd hr
    have hp2 : p≠2 := fun he => h2r (he ▸ hpr)
    have hpn : p ∣ n := hpr.trans ⟨2^s,by simpa only [Nat.mul_comm r] using h2⟩
    obtain ⟨e,q,hpq,hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hqd : q ∣ n := ⟨p^e,by simpa only [Nat.mul_comm q] using hfac⟩
    have hq : 0<q := by
      by_contra! hz
      have hq0 : q=0 := by omega
      rw [hq0,mul_zero] at hfac
      omega
    have hql : q<n := lt_of_le_of_ne (Nat.le_of_dvd hn hqd) (fun he => hpq (he.symm ▸ hpn))
    have hcop : (p^e).Coprime q := Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hpq)
    obtain ⟨α,β,hab,ha,hb⟩ := split_coprime_annihilator hcop (hfac ▸ hann)
    have hv (γ : AddChar G ℂ) (hg : q • γ = 0) : γ=0 ∨ amplitude A γ=0 := by
      by_cases hγ : γ=0
      · exact Or.inl hγ
      · exact Or.inr (ih q hql hq (hqd.trans hd) γ hg hγ)
    let _ : Fact p.Prime := ⟨hp⟩
    rw [← hab]
    exact amplitude_vanish_of_prime_twist_or_principal hB3 hS hp2 (hpn.trans hd) ha
      (hab.symm ▸ hχ) (hv β hb) (hv (β+β) (by rw [smul_add,hb,zero_add]))

end W34HallMixed
