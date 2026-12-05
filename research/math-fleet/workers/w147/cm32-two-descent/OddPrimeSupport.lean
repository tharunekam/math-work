import Mathlib.Algebra.Prime.Defs
import Mathlib.Data.Int.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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

/-- Divisibility propagates among three numbers separated by one common step. -/
private theorem all_if_one {d A B C S : ℤ} (hAB : A-B=S) (hCA : C-A=S) (hs : d ∣ S)
    (h : d ∣ A ∨ d ∣ B ∨ d ∣ C) : d ∣ A ∧ d ∣ B ∧ d ∣ C := by
  have ha : d ∣ A := by
    rcases h with h | h | h
    · exact h
    · rw [show A = B+S by linarith]
      exact dvd_add h hs
    · rw [show A = C-S by linarith]
      exact dvd_sub h hs
  refine ⟨ha, ?_, ?_⟩
  · rw [show B = A-S by linarith]
    exact dvd_sub ha hs
  · rw [show C = A+S by linarith]
    exact dvd_add ha hs

/-- A prime outside 2 cannot divide exactly two of the three squarefree covering
coefficients if a primitive local solution exists. The displayed divisibility
argument uses only the two equations and divisibility of their values. -/
theorem odd_prime_forces_imprimitive {p a b c u v z w : ℤ} (hp : Prime p)
    (hodd : ¬ p ∣ 2) (ha : ¬ p*p ∣ a) (hb : ¬ p*p ∣ b) (hc : ¬ p*p ∣ c)
    (hpair : (p ∣ a ∧ p ∣ b) ∨ (p ∣ a ∧ p ∣ c) ∨ (p ∣ b ∧ p ∣ c))
    (hunit : ¬ p ∣ a ∨ ¬ p ∣ b ∨ ¬ p ∣ c)
    (hAB : a*u^2-b*v^2=w^2) (hCA : c*z^2-a*u^2=w^2) :
    p ∣ u ∧ p ∣ v ∧ p ∣ z ∧ p ∣ w := by
  have hw2 : p ∣ w^2 := by
    rcases hpair with ⟨pa,pb⟩ | ⟨pa,pc⟩ | ⟨pb,pc⟩
    · rw [← hAB]
      exact dvd_sub (dvd_mul_of_dvd_left pa _) (dvd_mul_of_dvd_left pb _)
    · rw [← hCA]
      exact dvd_sub (dvd_mul_of_dvd_left pc _) (dvd_mul_of_dvd_left pa _)
    · have hdiff : c*z^2-b*v^2=2*w^2 := by linarith
      have htwice : p ∣ 2*w^2 := hdiff ▸ dvd_sub (dvd_mul_of_dvd_left pc _) (dvd_mul_of_dvd_left pb _)
      exact (hp.dvd_mul.mp htwice).resolve_left hodd
  have hw := hp.dvd_of_dvd_pow hw2
  have hone : p ∣ a*u^2 ∨ p ∣ b*v^2 ∨ p ∣ c*z^2 := by
    rcases hpair with h | h | h
    · exact Or.inl (dvd_mul_of_dvd_left h.1 _)
    · exact Or.inl (dvd_mul_of_dvd_left h.1 _)
    · exact Or.inr (Or.inl (dvd_mul_of_dvd_left h.1 _))
  obtain ⟨hA, hB, hC⟩ := all_if_one hAB hCA hw2 hone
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
