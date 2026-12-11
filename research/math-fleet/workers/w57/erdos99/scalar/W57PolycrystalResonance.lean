import Mathlib

namespace W57.PolycrystalResonance

/-- Conditional aggregate Pick bound and true global comparison. -/
theorem resonant_budget (n k D gamma G E : ℝ)
    (hl : 1+k*D^2+gamma*D ≤ n)
    (hu : n ≤ k*D^2+G/2+E) :
    2*(1+gamma*D-E) ≤ G := by
  linarith only [hl,hu]

/-- Separate the short-primitive contribution from the long ones. -/
theorem short_side_budget (G S L D gamma : ℝ)
    (hg : (3/2)*gamma*D ≤ G)
    (hs : G ≤ S+L)
    (hl : L ≤ gamma*D/2) :
    gamma*D ≤ S := by
  linarith only [hg,hs,hl]

/-- An individual nonnegative area deficit is controlled by the
global comparison, when its weighted contribution is included. -/
theorem coset_deficit (n k D gamma E B d s H : ℝ)
    (hs : 0 < s) (hsH : s ≤ H^2)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hl : 1+k*D^2+gamma*D ≤ n)
    (hu : n ≤ k*D^2+E+B-d/s)
    (hE : E+B ≤ gamma*D+D) :
    d ≤ H^2*D := by
  have h1 : d/s ≤ D := by linarith only [hl,hu,hE]
  have h2 := (div_le_iff₀ hs).mp h1
  have h3 := mul_le_mul_of_nonneg_right hsH hD
  nlinarith only [h2,h3]

/-- Positive area of the swept strip contradicts the linear deficit budget. -/
theorem swept_strip_contradiction (D c r ell delta C : ℝ)
    (hD : 0 < D) (hr : 0 ≤ r)
    (hell : c*D ≤ ell)
    (hdelta : 3*r*ell/8 ≤ delta)
    (hbound : delta ≤ C*D)
    (hstrict : C < 3*r*c/8) : False := by
  have h1 := mul_le_mul_of_nonneg_left hell hr
  have h2 := mul_lt_mul_of_pos_right hstrict hD
  nlinarith only [h1,h2,hdelta,hbound]

/-- The middle of a long segment in a nearly circular hull is deep.
This is the coordinate identity, not the geometric compactness step. -/
theorem segment_norm_identity (a x₁ x₂ y₁ y₂ : ℝ) :
    ((1-a)*x₁+a*y₁)^2 + ((1-a)*x₂+a*y₂)^2 =
      (1-a)*(x₁^2+x₂^2)+a*(y₁^2+y₂^2)-
        a*(1-a)*((x₁-y₁)^2+(x₂-y₂)^2) := by
  ring

#print axioms resonant_budget
#print axioms short_side_budget
#print axioms coset_deficit
#print axioms swept_strip_contradiction
#print axioms segment_norm_identity

end W57.PolycrystalResonance
