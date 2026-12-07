import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Compact gauge group and its unique Haar probability

A unitary matrix belongs to the product of its closed unit coordinate discs.
The two unitary equations cut out a closed subset of this compact product.
This gives compactness of the exact matrix topology in the registered group.
-/

namespace W9061591.WilsonHaar

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set TopologicalSpace

theorem compact_unitary (n : ℕ) : CompactSpace (UnitaryRepresentation n) := by
  let I := Fin (n+1)
  let M := Matrix I I ℂ
  let D : Set ℂ := Metric.closedBall 0 1
  let K : Set M := Set.univ.pi (fun _ : I => Set.univ.pi (fun _ : I => D))
  have kd : IsCompact D := isCompact_closedBall _ _
  have kc : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => kd
  have hi : Continuous (fun A : M => A) := continuous_id
  have hs : Continuous (fun A : M => star A) := hi.matrix_conjTranspose
  have closed : IsClosed (Matrix.unitaryGroup I ℂ : Set M) := by
    change IsClosed ({A : M | star A * A = 1} ∩ {A : M | A * star A = 1})
    exact (isClosed_eq (hs.matrix_mul hi) continuous_const).inter
      (isClosed_eq (hi.matrix_mul hs) continuous_const)
  have sub : (Matrix.unitaryGroup I ℂ : Set M) ⊆ K := by
    intro A h i _ j _
    change dist (A i j) 0 ≤ 1
    rw [dist_zero_right]
    exact entry_norm_bound_of_unitary h i j
  exact isCompact_iff_compactSpace.mp (kc.of_isClosed_subset closed sub)

theorem compact_image (g : GaugeGroup) : CompactSpace g.image := by
  have := compact_unitary g.n
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact

theorem existsUnique_probability_haar (g : GaugeGroup) :
    ∃! μ : Measure g.image, IsProbabilityMeasure μ ∧ μ.IsHaarMeasure := by
  have := compact_image g
  let K : PositiveCompacts g.image := ⊤
  let μ := Measure.haarMeasure K
  have hK : (K : Set g.image) = univ := PositiveCompacts.coe_top
  have hm : IsProbabilityMeasure μ := ⟨by
    change Measure.haarMeasure K univ = 1
    rw [← hK]
    exact Measure.haarMeasure_self⟩
  have := hm
  have hh : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K
  have := hh
  refine ⟨μ, ⟨hm,hh⟩, ?_⟩
  rintro ν ⟨pν,hν⟩
  have := pν
  have := hν
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ

end W9061591.WilsonHaar
