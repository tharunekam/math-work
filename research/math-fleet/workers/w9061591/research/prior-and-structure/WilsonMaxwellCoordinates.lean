import WilsonColorAdjoint
import WilsonJetPost

namespace W9061591.MaxwellJets
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Maxwell

/-- Trace-normalized color coordinates, finite shell bases, and the adjoint action
on every curvature jet, for the exact registered definition. -/
theorem coordinates_exist (g : GaugeGroup) : Nonempty (Coordinates g) := by
  classical
  obtain ⟨m,e,hform⟩ := W9061591.WilsonLie.exists_color_equiv g
  let matrix := g.lieAlgebra.subtype.comp e.toLinearMap
  have hcolors : LinearMap.range matrix = g.lieAlgebra := by
    ext X
    constructor
    · rintro ⟨c, rfl⟩
      exact (e c).property
    · intro hx
      exact ⟨e.symm ⟨X,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨X,hx⟩)⟩
  exact ⟨{
    m := m
    matrix := matrix
    colors := hcolors
    traceForm := hform
    shell := shell m
    shell_iff := fun _ A => mem_shell A
    rank := fun j => Module.finrank ℝ (shell m j)
    basis := shellBasis m
    rotate := fun u j => shellPost (j := j) (W9061591.WilsonLie.colorAdjoint e u).toContinuousLinearMap
    adjoint := fun u _ A a b v => W9061591.WilsonLie.colorAdjoint_val e u (A.val a b v)
  }⟩

end W9061591.MaxwellJets
