import GenericRotationSpectrum
import TemplatePlacement

namespace Erdos132.GenericRotationSpectrum

open Finset
open Erdos132.TemplatePlacement (place site cross_dist)
open Erdos132.TwoRingGeometry (crossSpectrum)
open scoped Classical ComplexConjugate

/-- Common translation and the Euclidean chart preserve the actual unsquared cross spectrum. -/
theorem physical_cross (A B : Finset ℂ) (c u : ℂ) :
    crossSpectrum (place c 1 A) (place c u B) = cross A B u := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x,y⟩,pair,len⟩ := mem_image.mp hd
    obtain ⟨xm,ym⟩ := mem_product.mp pair
    obtain ⟨a,aA,rfl⟩ := mem_image.mp xm
    obtain ⟨b,bB,rfl⟩ := mem_image.mp ym
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨aA,bB⟩,(cross_dist c u a b).symm.trans len⟩
  · intro hd
    obtain ⟨⟨a,b⟩,pair,len⟩ := mem_image.mp hd
    obtain ⟨aA,bB⟩ := mem_product.mp pair
    apply mem_image.mpr
    exact ⟨(site c 1 a,site c u b),mem_product.mpr
      ⟨mem_image_of_mem (site c 1) aA,mem_image_of_mem (site c u) bB⟩,
      (cross_dist c u a b).trans len⟩

/-- Exact generically attained physical cross-spectrum cardinality including empty
templates or templates through the center; the explicit exceptions are independent of c. -/
theorem physical_exact_card (A B : Finset ℂ) {u : ℂ} (unit : ‖u‖=1)
    (outside : u∉exceptional (signatures A B)) (c : ℂ) :
    (crossSpectrum (place c 1 A) (place c u B)).card =
      ((A ×ˢ B).image (fun e => (‖e.1‖^2+‖e.2‖^2,e.2*conj e.1))).card := by
  rw [physical_cross]
  exact exact_card A B unit outside

end Erdos132.GenericRotationSpectrum

#print axioms Erdos132.GenericRotationSpectrum.physical_cross
#print axioms Erdos132.GenericRotationSpectrum.physical_exact_card
