import WilsonPolynomialSectors

namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open YangMills

theorem curvature_iff_sector_rank {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) :
    HasCurvatureFieldContent T ↔ ∃ B : Maxwell.Coordinates g, ∀ d,
      Module.finrank ℂ (sector B d) = Module.finrank ℂ (T.Field d) := by
  constructor
  · rintro ⟨B,S,hS,eqs⟩
    have same : S = sector B := by
      funext d
      exact Submodule.ext fun p => (hS d p).trans (mem_sector B d p).symm
    subst S
    refine ⟨B,fun d => ?_⟩
    obtain ⟨e⟩ := eqs d
    exact e.finrank_eq
  · rintro ⟨B,h⟩
    refine ⟨B,sector B,mem_sector B,fun d => ?_⟩
    have : FiniteDimensional ℂ (sector B d) := sector_finite B d
    exact ⟨LinearEquiv.ofFinrankEq _ _ (h d)⟩

end W9061591.MaxwellSectors
