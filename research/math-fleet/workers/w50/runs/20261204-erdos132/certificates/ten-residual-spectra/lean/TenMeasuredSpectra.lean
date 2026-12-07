import TenPhysicalSpectra
import PrimaryObservedValues

namespace Erdos132.TenUnivariate
open Erdos132.PlanarGram (Plane)
open Erdos132.PhysicalPrimaryCatalogue (Measured Observed)
open Erdos132.ReflectedPattern (colour)

theorem residual_observed :
    ∀ t ∈ residual, @Observed 10 t.2.base.palette ⟨t.2.palette_pos.ne'⟩ t.2.base.word := by
  decide +kernel

/-- The only input from a finite primary ten-site catalogue is the equality
pattern of the 45 squared edge lengths, with an arbitrary physical site order. -/
theorem normalize_measured {i : ℕ} {s : Packet} (entry : (i,s)∈residual)
    {B : Finset Plane} (q : Fin 10 ≃ B)
    (shape : @Measured 10 s.base.palette ⟨s.palette_pos.ne'⟩ B q s.base.word) :
    ∃ x : Fin s.base.palette → ℝ, Function.Injective x ∧ (∀ h,0<x h) ∧
      (∀ j k : Fin 10, j<k → Erdos132.PlanarGram.sqDist (q j).val (q k).val =
        x (@colour 10 s.base.palette ⟨s.palette_pos.ne'⟩ s.base.word j k)) ∧
      horner (x s.generatorHue/x s.baseHue) s.model.root.coefficients=0 ∧
      ∀ a : Fin s.model.lengths.length, ((s.model.lengths[a.val]).denominator : ℝ) *
        (x (s.measuredHue a)/x s.baseHue) =
        horner (x s.generatorHue/x s.baseHue) (s.model.lengths[a.val]).coefficients := by
  letI : NeZero s.base.palette := ⟨s.palette_pos.ne'⟩
  obtain ⟨x,inj,pos,edges⟩ := Erdos132.PhysicalPrimaryCatalogue.parameters q
    (residual_observed (i,s) entry) shape
  exact ⟨x,inj,pos,edges,s.physical (fun j=>(q j).val) x inj (fun h=>(pos h).ne') edges⟩

end Erdos132.TenUnivariate
#print axioms Erdos132.TenUnivariate.residual_observed
#print axioms Erdos132.TenUnivariate.normalize_measured
