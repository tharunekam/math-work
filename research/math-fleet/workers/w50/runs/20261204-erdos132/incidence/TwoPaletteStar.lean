import Mathlib

namespace Erdos132.TwoPaletteStar

/-- Determinant of the twice-anchored Gram matrix for three leaves at radius d. -/
def gram {F : Type*} [CommRing F] (d x y z : F) : F :=
  8*d^3 + 2*(2*d-x)*(2*d-y)*(2*d-z) -
    2*d*((2*d-x)^2+(2*d-y)^2+(2*d-z)^2)

theorem gram_eee {F : Type*} [CommRing F] (h3 : (3:F)=0) (d e : F) :
    gram d e e e = e^3 := by
  unfold gram
  linear_combination (2*d*e^2-e^3) * h3

theorem gram_eed {F : Type*} [CommRing F] (h3 : (3:F)=0) (d e : F) :
    gram d e e d = d*(d+e)^2 := by
  unfold gram
  linear_combination (-d^3+2*d^2*e-d*e^2) * h3

theorem gram_ede {F : Type*} [CommRing F] (h3 : (3:F)=0) (d e : F) :
    gram d e d e = d*(d+e)^2 := by
  unfold gram
  linear_combination (-d^3+2*d^2*e-d*e^2) * h3

theorem gram_edd {F : Type*} [CommRing F] (h3 : (3:F)=0) (d e : F) :
    gram d e d d = d*e^2 := by
  unfold gram
  linear_combination (2*d^2*e-d*e^2) * h3

theorem gram_dee {F : Type*} [CommRing F] (h3 : (3:F)=0) (d e : F) :
    gram d d e e = d*(d+e)^2 := by
  unfold gram
  linear_combination (-d^3+2*d^2*e-d*e^2) * h3

theorem gram_ded {F : Type*} [CommRing F] (h3 : (3:F)=0) (d e : F) :
    gram d d e d = d*e^2 := by
  unfold gram
  linear_combination (2*d^2*e-d*e^2) * h3

theorem gram_dde {F : Type*} [CommRing F] (h3 : (3:F)=0) (d e : F) :
    gram d d d e = d*e^2 := by
  unfold gram
  linear_combination (2*d^2*e-d*e^2) * h3

theorem gram_ddd {F : Type*} [CommRing F] (h3 : (3:F)=0) (d e : F) :
    gram d d d d = d^3 := by
  unfold gram
  linear_combination (d^3) * h3

/-- Three same-radius leaves in a nonzero two-label palette force opposite labels
and exactly one of the three chords equal to the radius. -/
theorem star_pattern {F : Type*} [Field F] (h3 : (3:F)=0)
    (d e x y z : F) (hd : d ≠ 0) (he : e ≠ 0)
    (hx : x=d ∨ x=e) (hy : y=d ∨ y=e) (hz : z=d ∨ z=e)
    (hg : gram d x y z=0) :
    d+e=0 ∧ ((x=d ∧ y=e ∧ z=e) ∨
      (x=e ∧ y=d ∧ z=e) ∨ (x=e ∧ y=e ∧ z=d)) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    rw [hx,hy,hz] at hg
  · rw [gram_ddd h3] at hg
    exact False.elim ((pow_ne_zero 3 hd) hg)
  · rw [gram_dde h3] at hg
    exact False.elim ((mul_ne_zero hd (pow_ne_zero 2 he)) hg)
  · rw [gram_ded h3] at hg
    exact False.elim ((mul_ne_zero hd (pow_ne_zero 2 he)) hg)
  · rw [gram_dee h3] at hg
    have hsq : (d+e)^2=0 := (mul_eq_zero.mp hg).resolve_left hd
    have hs : d+e=0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hsq
    exact ⟨hs, Or.inl ⟨hx,hy,hz⟩⟩
  · rw [gram_edd h3] at hg
    exact False.elim ((mul_ne_zero hd (pow_ne_zero 2 he)) hg)
  · rw [gram_ede h3] at hg
    have hsq : (d+e)^2=0 := (mul_eq_zero.mp hg).resolve_left hd
    have hs : d+e=0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hsq
    exact ⟨hs, Or.inr (Or.inl ⟨hx,hy,hz⟩)⟩
  · rw [gram_eed h3] at hg
    have hsq : (d+e)^2=0 := (mul_eq_zero.mp hg).resolve_left hd
    have hs : d+e=0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hsq
    exact ⟨hs, Or.inr (Or.inr ⟨hx,hy,hz⟩)⟩
  · rw [gram_eee h3] at hg
    exact False.elim ((pow_ne_zero 3 he) hg)

theorem nonopposite_star_impossible {F : Type*} [Field F] (h3 : (3:F)=0)
    (d e x y z : F) (hd : d ≠ 0) (he : e ≠ 0) (hne : d+e ≠ 0)
    (hx : x=d ∨ x=e) (hy : y=d ∨ y=e) (hz : z=d ∨ z=e)
    (hg : gram d x y z=0) : False :=
  hne (star_pattern h3 d e x y z hd he hx hy hz hg).1

/-- Ten triples on five leaves each contain one same-color edge. Every edge
is counted three times, an impossibility. No Boolean enumeration is needed. -/
theorem five_leaf_obstruction (a b c d e f g h i j : ℕ)
    (h012 : a+b+e=1) (h013 : a+c+f=1) (h014 : a+d+g=1)
    (h023 : b+c+h=1) (h024 : b+d+i=1) (h034 : c+d+j=1)
    (h123 : e+f+h=1) (h124 : e+g+i=1) (h134 : f+g+j=1)
    (h234 : h+i+j=1) : False := by omega

theorem five_of_degree_bounds (n da db : ℕ)
    (h : n ≤ 1+da+db) (ha : da ≤ 2) (hb : db ≤ 2) : n ≤ 5 := by omega

theorem nine_of_degree_bounds (n da db : ℕ)
    (h : n ≤ 1+da+db) (ha : da ≤ 4) (hb : db ≤ 4) : n ≤ 9 := by omega

end Erdos132.TwoPaletteStar

#print axioms Erdos132.TwoPaletteStar.gram_eee
#print axioms Erdos132.TwoPaletteStar.gram_eed
#print axioms Erdos132.TwoPaletteStar.gram_ede
#print axioms Erdos132.TwoPaletteStar.gram_edd
#print axioms Erdos132.TwoPaletteStar.gram_dee
#print axioms Erdos132.TwoPaletteStar.gram_ded
#print axioms Erdos132.TwoPaletteStar.gram_dde
#print axioms Erdos132.TwoPaletteStar.gram_ddd
#print axioms Erdos132.TwoPaletteStar.star_pattern
#print axioms Erdos132.TwoPaletteStar.nonopposite_star_impossible
#print axioms Erdos132.TwoPaletteStar.five_leaf_obstruction
#print axioms Erdos132.TwoPaletteStar.five_of_degree_bounds
#print axioms Erdos132.TwoPaletteStar.nine_of_degree_bounds
