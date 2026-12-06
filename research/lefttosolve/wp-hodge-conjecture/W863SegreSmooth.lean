import W863SegreDifferential
import W863SegreConnected

/-! The Segre variety is a smooth connected projective variety in exactly the
sense of the registered Hodge statement, including the real immersion and the
continuity of each local inverse. No Künneth formula is used. -/

namespace W863SegreSmooth

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus W863SegreProduct
open W863FlagGeometry W863SegreAffine W863SegreChartCover W863SegreDifferential

/-- The standard product of two projective spaces meets every hypothesis in
the registered definition of a smooth connected projective variety. -/
theorem smoothProj_product (a b : ℕ) :
    SmoothProj (dim a b) (a + b) (image (Full a) (Full b)) := by
  refine ⟨W863SegreEquations.projAlg_image ⊤ ⊤, W863SegreConnected.isConnected_variety a b, ?_⟩
  intro x hx
  obtain ⟨i, j, hxV⟩ := exists_chart_of_mem hx
  refine ⟨Set.univ, ambientChart i j, W863SegreAffine.lift i j, W863SegreAffine.read i j,
    ?_, isOpen_ambientChart i j, hxV, chart_image i j, ?_,
    fun u _ => read_lift i j u, fun u _ => injective_fderiv i j u⟩
  · exact ⟨isOpen_univ, (differentiable_lift i j).differentiableOn,
      fun u _ => ⟨lift_ne_zero i j u, image_point i j u⟩⟩
  · exact fun M hM => (differentiableAt_read i j M hM.2).continuousAt.continuousWithinAt

end W863SegreSmooth
