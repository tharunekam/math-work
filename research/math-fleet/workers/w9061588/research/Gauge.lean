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
    have : Subsingleton (Fin (0 + 1)) := ⟨fun i j => Fin.ext (by omega)⟩
    constructor
    · intro h t
      have hX : X = 0 := (Submodule.mem_bot ℝ).1 h
      subst X
      exact ⟨1, by simp⟩
    · intro h
      have hconst : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 := by
        funext t
        obtain ⟨u, hu⟩ := h t
        have hu1 : u = 1 := Subsingleton.elim _ _
        simpa [hu1] using hu.symm
      have hentry (t : ℝ) : NormedSpace.exp (t • X 0 0) = 1 := by
        have hd : t • X = Matrix.diagonal (fun _ : Fin 1 => t • X 0 0) := by
          apply Matrix.ext
          intro i j
          have hi : i = 0 := Subsingleton.elim _ _
          have hj : j = 0 := Subsingleton.elim _ _
          subst i
          subst j
          simp
        have hx := congrFun hconst t
        change NormedSpace.exp (t • X) = 1 at hx
        rw [hd, Matrix.exp_diagonal] at hx
        simpa using congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hx
      have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X 0 0)) (X 0 0) 0 := by
        simpa using hasDerivAt_exp_smul_const (X 0 0) (0 : ℝ)
      have hf : (fun t : ℝ => NormedSpace.exp (t • X 0 0)) = fun _ => 1 := funext hentry
      rw [hf] at hd
      have hzero : X 0 0 = 0 := hd.unique (hasDerivAt_const _ _)
      apply (Submodule.mem_bot ℝ).2
      apply Matrix.ext
      intro i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      exact hzero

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
