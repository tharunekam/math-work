import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

namespace BSDResearch.CM32TwoDescent

private theorem square_dvd_square {p t : ℤ} (h : p ∣ t) : p*p ∣ t^2 := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u^2, by ring⟩

private theorem prime_dvd_coordinate {p a t : ℤ} (hp : Prime p)
    (ha : ¬ p*p ∣ a) (h : p*p ∣ a*t^2) : p ∣ t := by
  by_contra hn
  have hnt : ¬ p ∣ t^2 := fun ht ↦ hn (hp.dvd_of_dvd_pow ht)
  have hpab : p ∣ a*t^2 := (dvd_mul_right p p).trans h
  obtain ⟨b, rfl⟩ := (hp.dvd_mul.mp hpab).resolve_right hnt
  obtain ⟨k, hk⟩ := h
  have hcancel : b*t^2 = p*k := by
    apply mul_left_cancel₀ hp.ne_zero
    simpa only [mul_assoc] using hk
  have hb : p ∣ b := (hp.dvd_mul.mp (show p ∣ b*t^2 from ⟨k,hcancel⟩)).resolve_right hnt
  obtain ⟨m, rfl⟩ := hb
  exact ha ⟨m, by ring⟩

/-- Divisibility propagates to three terms separated by a common step modulo d. -/
private theorem all_if_one {d A B C S : ℤ} (hAB : d ∣ (A-B)-S)
    (hCA : d ∣ (C-A)-S) (hs : d ∣ S)
    (h : d ∣ A ∨ d ∣ B ∨ d ∣ C) : d ∣ A ∧ d ∣ B ∧ d ∣ C := by
  have h₁ : d ∣ A-B := by simpa only [sub_add_cancel] using dvd_add hAB hs
  have h₂ : d ∣ C-A := by simpa only [sub_add_cancel] using dvd_add hCA hs
  have ha : d ∣ A := by
    rcases h with x | x | x
    · exact x
    · simpa only [sub_add_cancel] using dvd_add h₁ x
    · convert dvd_sub x h₂ using 1 <;> ring
  refine ⟨ha, ?_, ?_⟩
  · convert dvd_sub ha h₁ using 1 <;> ring
  · simpa only [sub_add_cancel] using dvd_add h₂ ha

/-- For the two covering equations modulo p², if p is odd and occurs in exactly
two squarefree coefficients, every solution is divisible by p in all four
coordinates. Thus the covering has no primitive solution already modulo p². -/
theorem odd_prime_forces_imprimitive {p a b c u v z w : ℤ} (hp : Prime p)
    (hodd : ¬ p ∣ 2) (ha : ¬ p*p ∣ a) (hb : ¬ p*p ∣ b) (hc : ¬ p*p ∣ c)
    (hpair : (p ∣ a ∧ p ∣ b) ∨ (p ∣ a ∧ p ∣ c) ∨ (p ∣ b ∧ p ∣ c))
    (hunit : ¬ p ∣ a ∨ ¬ p ∣ b ∨ ¬ p ∣ c)
    (hAB : p*p ∣ (a*u^2-b*v^2)-w^2) (hCA : p*p ∣ (c*z^2-a*u^2)-w^2) :
    p ∣ u ∧ p ∣ v ∧ p ∣ z ∧ p ∣ w := by
  have H₁ := (dvd_mul_right p p).trans hAB
  have H₂ := (dvd_mul_right p p).trans hCA
  have hw2 : p ∣ w^2 := by
    rcases hpair with ⟨pa,pb⟩ | ⟨pa,pc⟩ | ⟨pb,pc⟩
    · have hd : p ∣ a*u^2-b*v^2 := dvd_sub (dvd_mul_of_dvd_left pa _) (dvd_mul_of_dvd_left pb _)
      convert dvd_sub hd H₁ using 1 <;> ring
    · have hd : p ∣ c*z^2-a*u^2 := dvd_sub (dvd_mul_of_dvd_left pc _) (dvd_mul_of_dvd_left pa _)
      convert dvd_sub hd H₂ using 1 <;> ring
    · have hd : p ∣ c*z^2-b*v^2 := dvd_sub (dvd_mul_of_dvd_left pc _) (dvd_mul_of_dvd_left pb _)
      have htwice : p ∣ 2*w^2 := by
        convert dvd_sub (dvd_sub hd H₂) H₁ using 1 <;> ring
      exact (hp.dvd_mul.mp htwice).resolve_left hodd
  have hw := hp.dvd_of_dvd_pow hw2
  have hone : p ∣ a*u^2 ∨ p ∣ b*v^2 ∨ p ∣ c*z^2 := by
    rcases hpair with h | h | h
    · exact Or.inl (dvd_mul_of_dvd_left h.1 _)
    · exact Or.inl (dvd_mul_of_dvd_left h.1 _)
    · exact Or.inr (Or.inl (dvd_mul_of_dvd_left h.1 _))
  obtain ⟨hA, hB, hC⟩ := all_if_one H₁ H₂ hw2 hone
  have htwo : p*p ∣ a*u^2 ∨ p*p ∣ b*v^2 ∨ p*p ∣ c*z^2 := by
    rcases hunit with ua | ub | uc
    · exact Or.inl (dvd_mul_of_dvd_right
        (square_dvd_square (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hA).resolve_left ua))) _)
    · exact Or.inr (Or.inl (dvd_mul_of_dvd_right
        (square_dvd_square (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hB).resolve_left ub))) _))
    · exact Or.inr (Or.inr (dvd_mul_of_dvd_right
        (square_dvd_square (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hC).resolve_left uc))) _))
  obtain ⟨ha2, hb2, hc2⟩ := all_if_one hAB hCA (square_dvd_square hw) htwo
  exact ⟨prime_dvd_coordinate hp ha ha2, prime_dvd_coordinate hp hb hb2,
    prime_dvd_coordinate hp hc hc2, hw⟩

end BSDResearch.CM32TwoDescent

#print axioms BSDResearch.CM32TwoDescent.odd_prime_forces_imprimitive
