import Mathlib

namespace W9061577.NormValuation

def binary {K : Type*} [CommRing K] (n y z : K) : K := y^3-y*z^2+n*z^3

theorem binary_scale {K : Type*} [CommRing K] (n c y z : K) :
    binary n (c*y) (c*z)=c^3*binary n y z := by
  unfold binary
  ring

theorem only_zero {K : Type*} [Field K] (n y z : K)
    (inert : ∀ t : K, t^3-t+n≠0) (h : binary n y z=0) : y=0 ∧ z=0 := by
  by_cases hz : z=0
  · subst z
    exact ⟨by simpa [binary] using h,rfl⟩
  · exfalso
    apply inert (z⁻¹*y)
    have H : binary n (z⁻¹*y) (z⁻¹*z)=0 := by rw [binary_scale, h, mul_zero]
    simpa [binary, hz] using H

theorem prime_free {p : ℕ} [Fact p.Prime] (n y z : ℤ)
    (inert : ∀ t : ZMod p, t^3-t+(n : ZMod p)≠0)
    (unit : ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) :
    ¬ (p : ℤ) ∣ binary n y z := by
  intro h
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd (binary n y z) p).2 h
  have h0 : binary (n : ZMod p) (y : ZMod p) (z : ZMod p)=0 := by
    simpa [binary] using hc
  obtain ⟨hy,hz⟩ := only_zero _ _ _ inert h0
  rcases unit with hy'|hz'
  · exact hy' ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).1 hy)
  · exact hz' ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 hz)

theorem exact_power {p : ℕ} [Fact p.Prime] (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (e : ℕ) :
    padicValInt p ((p : ℤ)^e*u)=e := by
  have hu0 : u≠0 := by
    intro h
    exact hu (h ▸ dvd_zero _)
  have hp0 : (p : ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction e with
  | zero => simpa using padicValInt.eq_zero_of_not_dvd hu
  | succ e ih =>
    have he : (p : ℤ)^e*u≠0 := mul_ne_zero (pow_ne_zero e hp0) hu0
    calc
      padicValInt p ((p : ℤ)^(e+1)*u)
          = padicValInt p (((p : ℤ)^e*u)*p) := by rw [pow_succ]; ring_nf
      _ = e+1 := by rw [padicValInt_mul_eq_succ _ he, ih]

theorem norm_exponent {p : ℕ} [Fact p.Prime] (n y z : ℤ) (t : ℕ)
    (inert : ∀ x : ZMod p, x^3-x+(n : ZMod p)≠0)
    (unit : ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) :
    padicValInt p (binary n ((p : ℤ)^t*y) ((p : ℤ)^t*z))=t*3 := by
  rw [binary_scale, ← pow_mul, exact_power _ (prime_free _ _ _ inert unit)]

end W9061577.NormValuation
