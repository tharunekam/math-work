import Mathlib

namespace Erdos132.PrimeRootExistence

open Polynomial
noncomputable section

/-- Schur's argument: every nonconstant integral polynomial has a root
in the prime field of some arbitrarily large prime. This does not require
Chebotarev, splitting of the entire polynomial, or irreducibility. -/
theorem prime_divisor_of_value (f : ℤ[X]) (hf : 0 < f.natDegree)
    (B : ℕ) : ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ b : ℤ, (p : ℤ) ∣ f.eval b := by
  have hf0 : f ≠ 0 := by
    intro h
    simp [h] at hf
  obtain ⟨u, hu⟩ := f.exists_max_root hf0
  let a : ℤ := u + 1
  let c : ℤ := f.eval a
  have hc : c ≠ 0 := by
    intro h
    have h' : f.IsRoot a := h
    have hle := hu a h'
    dsimp [a] at hle
    omega
  let m : ℤ := (B.factorial : ℤ)
  have hm : m ≠ 0 := by
    change (B.factorial : ℤ) ≠ 0
    exact_mod_cast (Nat.factorial_ne_zero B)
  let g : ℤ[X] := f.comp (C a + C (c*m) * X)
  have hg : 0 < g.natDegree := by
    have hC : (C (c*m) : ℤ[X]) ≠ 0 := by
      simpa using (mul_ne_zero hc hm)
    dsimp only [g]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_add,
      Polynomial.natDegree_mul_X hC, Polynomial.natDegree_C, zero_add, mul_one]
    exact hf
  have hminus : g - C c ≠ 0 := by
    intro h
    have hh : g = C c := sub_eq_zero.mp h
    simp [hh] at hg
  have hplus : g - C (-c) ≠ 0 := by
    intro h
    have hh : g = C (-c) := sub_eq_zero.mp h
    simp [hh] at hg
  obtain ⟨u₁, h₁⟩ := (g - C c).exists_max_root hminus
  obtain ⟨u₂, h₂⟩ := (g - C (-c)).exists_max_root hplus
  let t : ℤ := max u₁ u₂ + 1
  have ht₁ : g.eval t ≠ c := by
    intro h
    have hroot : (g - C c).IsRoot t := by simp [Polynomial.IsRoot, h]
    have hle := h₁ t hroot
    have hmax := le_max_left u₁ u₂
    dsimp [t] at hle
    omega
  have ht₂ : g.eval t ≠ -c := by
    intro h
    have hroot : (g - C (-c)).IsRoot t := by simp [Polynomial.IsRoot, h]
    have hle := h₂ t hroot
    have hmax := le_max_right u₁ u₂
    dsimp [t] at hle
    omega
  let b : ℤ := a + c*m*t
  have hgb : g.eval t = f.eval b := by
    simp [g,b,Polynomial.eval_comp]
  obtain ⟨q,hq⟩ := Polynomial.sub_dvd_eval_sub b a f
  let r : ℤ := 1 + m*t*q
  have hprod : f.eval b = c*r := by
    change f.eval b - c = (b-a)*q at hq
    dsimp [b] at hq ⊢
    dsimp [r]
    linear_combination hq
  have hr₁ : r ≠ 1 := by
    intro h
    apply ht₁
    rw [hgb,hprod,h,mul_one]
  have hr₂ : r ≠ -1 := by
    intro h
    apply ht₂
    rw [hgb,hprod,h,mul_neg_one]
  have hr : r.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq r with he | he
    · exact hr₁ (by simpa [h] using he)
    · exact hr₂ (by simpa [h] using he)
  obtain ⟨p,hp,hpd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hr
  have hpdr : (p : ℤ) ∣ r := Int.natCast_dvd.mpr hpd
  have hpB : B < p := by
    by_contra hn
    have hle : p ≤ B := by omega
    have hpm : (p : ℤ) ∣ m := by
      change (p : ℤ) ∣ (B.factorial : ℤ)
      exact_mod_cast (Nat.dvd_factorial hp.pos hle)
    have hpr : (p : ℤ) ∣ m*t*q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpm t) q
    have hpone : (p : ℤ) ∣ (1 : ℤ) := by
      have hsub := dvd_sub hpdr hpr
      change (p : ℤ) ∣ (1 + m*t*q) - m*t*q at hsub
      simpa using hsub
    have hpone' : p ∣ 1 := by exact_mod_cast hpone
    exact hp.ne_one (Nat.dvd_one.mp hpone')
  exact ⟨p,hpB,hp,b,by rw [hprod]; exact dvd_mul_of_dvd_right hpdr c⟩

/-- In particular, evaluation of the integer polynomial vanishes at
an actual element of ZMod p, rather than just in its algebraic closure. -/
theorem prime_field_root (f : ℤ[X]) (hf : 0 < f.natDegree) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ z : ZMod p, aeval z f = 0 := by
  obtain ⟨p,hpB,hp,b,hb⟩ := prime_divisor_of_value f hf B
  refine ⟨p,hpB,hp,(b : ZMod p),?_⟩
  have hz : ((f.eval b : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
  change f.eval₂ (algebraMap ℤ (ZMod p)) (algebraMap ℤ (ZMod p) b) = 0
  rw [Polynomial.eval₂_at_apply]
  simpa using hz

/-- The minimal polynomial of any real algebraic integer has roots
in prime fields of unbounded characteristic. -/
theorem integral_generator_prime_root (θ : ℝ) (hθ : IsIntegral ℤ θ) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ z : ZMod p, aeval z (minpoly ℤ θ) = 0 := by
  exact prime_field_root _ (minpoly.natDegree_pos hθ) B

end
end Erdos132.PrimeRootExistence

#print axioms Erdos132.PrimeRootExistence.prime_divisor_of_value
#print axioms Erdos132.PrimeRootExistence.prime_field_root
#print axioms Erdos132.PrimeRootExistence.integral_generator_prime_root
