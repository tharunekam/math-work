import Mathlib

namespace E138Regularity.Higher

/-- Subtracting the true anchor column removes the unknown horizontal-origin
dependence. The remaining two samples determine the whole affine edge value. -/
theorem interpolate_affine_edge_after_anchor {K:Type*} [Field K]
    (z u v g g₁ g₂ F F₁ F₂ a b:K) (hv:v≠u)
    (hz:F-g=a*z+b) (hu:F₁-g₁=a*u+b) (hw:F₂-g₂=a*v+b) :
    F=g+(v-z)/(v-u)*(F₁-g₁)+(z-u)/(v-u)*(F₂-g₂) := by
  rw [hu,hw]
  have e:F=g+(a*z+b):=by linear_combination hz
  rw [e]
  field_simp [sub_ne_zero.mpr hv]
  <;> ring

/-- Once the anchor maps have been localized, this specifies the four
coefficients of the physical biaffine interpolant without any compatibility
assumptions on the row-dependent slopes before localization. -/
theorem corrected_edge_model_is_biaffine {K:Type*} [Field K]
    (u v g₀ gₛ f₁ f₂ s₁ s₂ c₁ c₂:K) :
    ∃ a b c d:K,∀ x z:K,
      (g₀+gₛ*z)+(v-z)/(v-u)*(f₁+s₁*x-c₁)+(z-u)/(v-u)*(f₂+s₂*x-c₂)=
        a+b*x+c*z+d*x*z := by
  refine ⟨g₀+(v*(f₁-c₁)-u*(f₂-c₂))/(v-u),
    (v*s₁-u*s₂)/(v-u),gₛ+(f₂-c₂-f₁+c₁)/(v-u),(s₂-s₁)/(v-u),?_⟩
  intro x z
  simp only [div_eq_mul_inv]
  ring

end E138Regularity.Higher
