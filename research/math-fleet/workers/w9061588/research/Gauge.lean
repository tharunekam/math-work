import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace YangMillsCountermodel

noncomputable def trivialGauge : GaugeGroup where
  n := 0
  image := ⊥
  imageClosed := by rw [Subgroup.coe_bot]; exact isClosed_singleton
  lieAlgebra := ⊥
  generates X := by
    constructor
    · intro h t
      have hX : X = 0 := Submodule.mem_bot.mp h
      subst X
      exact ⟨1, by simp⟩
    · intro h
      have hconst : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 := by
        funext t
        obtain ⟨u, hu⟩ := h t
        have hu1 : u = 1 := Subsingleton.elim _ _
        simpa [hu1] using hu.symm
      have hder : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
        simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
      rw [hconst] at hder
      exact Submodule.mem_bot.mpr (hder.unique (hasDerivAt_const _ _))

noncomputable def trivialWilson : WilsonFamily trivialGauge := by
  letI : Unique trivialGauge.image := inferInstanceAs (Unique (⊥ : Subgroup (UnitaryRepresentation 0)))
  let μ : Measure trivialGauge.image := Measure.haarMeasure ⊤
  exact
    { period := fun p => ⟨p + 1, by omega⟩
      denominator := fun n => ⟨n + 1, by omega⟩
      periodStrict := fun _ _ h => Nat.succ_lt_succ h
      denominatorStrict := fun _ _ h => Nat.succ_lt_succ h
      beta := fun _ _ => 0
      haar := μ
      probability := ⟨Measure.haarMeasure_self⟩
      invariantHaar := by dsimp [μ]; infer_instance
      Token := Unit
      insertion := fun _ _ _ _ _ => 0 }

end YangMillsCountermodel
