import Mathlib

namespace Erdos132.SplitGramPalette

/-- Three planar vectors have singular Gram matrix. -/
theorem planar_gram (a b c d e f : ℝ) :
    (a*a+b*b)*(c*c+d*d)*(e*e+f*f) +
    2*(a*c+b*d)*(a*e+b*f)*(c*e+d*f) -
    (a*a+b*b)*(c*e+d*f)^2 -
    (c*c+d*d)*(a*e+b*f)^2 -
    (e*e+f*f)*(a*c+b*d)^2 = 0 := by ring

theorem gram_chord_identity (D u v w : ℝ)
    (h : D^3 + 2*(D-u/2)*(D-v/2)*(D-w/2) -
      D*(D-u/2)^2 - D*(D-v/2)^2 - D*(D-w/2)^2 = 0) :
    D*(2*u*v+2*u*w+2*v*w-u^2-v^2-w^2)=u*v*w := by
  linear_combination 4*h

/-- Chord label test after translating the common center to zero. -/
theorem equal_norm_chords (D u v w a b c d e f : ℝ)
    (ha : a*a+b*b=D) (hc : c*c+d*d=D) (he : e*e+f*f=D)
    (hu : u=(a-c)^2+(b-d)^2)
    (hv : v=(c-e)^2+(d-f)^2)
    (hw : w=(a-e)^2+(b-f)^2) :
    D*(2*u*v+2*u*w+2*v*w-u^2-v^2-w^2)=u*v*w := by
  have x : a*c+b*d=D-u/2 := by nlinarith [ha,hc,hu]
  have y : a*e+b*f=D-w/2 := by nlinarith [ha,he,hw]
  have z : c*e+d*f=D-v/2 := by nlinarith [hc,he,hv]
  have g := planar_gram a b c d e f
  rw [ha,hc,he,x,y,z] at g
  apply gram_chord_identity
  linear_combination g

theorem quadratic_filter (D u v w : ℝ)
    (h : D*(2*u*v+2*u*w+2*v*w-u^2-v^2-w^2)=u*v*w) :
    (2*D*w+u*v-2*D*(u+v))^2=u*v*(u-4*D)*(v-4*D) := by
  linear_combination -4*D*h

theorem chord_le_four (D u a b c d : ℝ)
    (ha : a*a+b*b=D) (hc : c*c+d*d=D)
    (hu : u=(a-c)^2+(b-d)^2) : u ≤ 4*D := by
  nlinarith [sq_nonneg (a+c),sq_nonneg (b+d)]

theorem two_roots (D u v w₁ w₂ : ℝ) (hD : D ≠ 0)
    (h₁ : (2*D*w₁+u*v-2*D*(u+v))^2=u*v*(u-4*D)*(v-4*D))
    (h₂ : (2*D*w₂+u*v-2*D*(u+v))^2=u*v*(u-4*D)*(v-4*D)) :
    w₁=w₂ ∨ D*(w₁+w₂)+u*v-2*D*(u+v)=0 := by
  have h : (4*D)*(w₁-w₂)*(D*(w₁+w₂)+u*v-2*D*(u+v))=0 := by
    linear_combination h₁-h₂
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have : D=0 := by rcases mul_eq_zero.mp h with h | h <;> norm_num at h ⊢ <;> assumption
      exact (hD this).elim
    · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr h

end Erdos132.SplitGramPalette
#print axioms Erdos132.SplitGramPalette.planar_gram
#print axioms Erdos132.SplitGramPalette.gram_chord_identity
#print axioms Erdos132.SplitGramPalette.equal_norm_chords
#print axioms Erdos132.SplitGramPalette.quadratic_filter
#print axioms Erdos132.SplitGramPalette.chord_le_four
#print axioms Erdos132.SplitGramPalette.two_roots
