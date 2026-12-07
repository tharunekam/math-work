import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2

/-!
# Counterexample to the scalar spectral transfer hypothesis

The registered reduction is due to Efim S. Markov (@fomamarkov-creator), upstream PR #217069.
The raw hierarchy and spectral definitions are those registered by @justusklocke-cloud.
The construction shows that R2.H2 is false for the raw hierarchies that it quantifies over.
-/

noncomputable section

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

namespace YangMillsCountermodel

/-- Pull back a Schwartz test function by the inverse affine Poincaré transformation. -/
noncomputable def affinePullback (s : PoincareCoordinates) (f : TestFunction) : TestFunction :=
  SchwartzMap.compSubConstCLM ℂ s.2
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.ofUnit s.1.val⁻¹) f)

@[simp] theorem affinePullback_apply (s : PoincareCoordinates) (f : TestFunction) (x : Spacetime) :
    affinePullback s f x = f ((s.1.val⁻¹).val (x - s.2)) := rfl

end YangMillsCountermodel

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

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

namespace YangMillsCountermodel

private noncomputable def lorentzOne : ProperLorentz :=
  ⟨1, LinearMap.det_id, fun _ => rfl, fun _ => Iff.rfl⟩

private noncomputable def lorentzMul (g h : ProperLorentz) : ProperLorentz :=
  ⟨g.val * h.val, by
      change LinearMap.det ((g.val.val * h.val.val).toLinearMap) = 1
      rw [ContinuousLinearMap.toLinearMap_mul, map_mul, g.property.1, h.property.1, one_mul],
    fun x => (g.property.2.1 _).trans (h.property.2.1 x),
    fun x => (g.property.2.2 _).trans (h.property.2.2 x)⟩

/-- Use the full affine symmetry coordinates, with the trivial unitary representation. -/
noncomputable def trivialPoincare (H : HilbertSpace) (L : FieldLabels) : PoincareAction H L := by
  letI : One PoincareCoordinates := ⟨(lorentzOne, 0)⟩
  letI : Mul PoincareCoordinates := ⟨fun g h =>
    (lorentzMul g.1 h.1, g.1.val.val h.2 + g.2)⟩
  exact
    { Symmetry := PoincareCoordinates
      onStates := fun _ => ContinuousLinearMap.id ℂ H.carrier
      onLabels := fun _ => LinearEquiv.refl ℂ L.carrier
      onTests := affinePullback
      pureTranslation := fun x => (lorentzOne, x)
      identity := rfl
      composition := fun _ _ => by ext; rfl
      unitary := fun _ _ => rfl
      stronglyContinuous := fun _ => continuous_const
      coordinates := Homeomorph.refl _
      identityCoordinates := ⟨rfl, rfl⟩
      productCoordinates := fun _ _ => ⟨rfl, rfl⟩
      translationCoordinates := fun _ => ⟨rfl, rfl⟩
      pullback := affinePullback_apply
      translationZero := rfl
      translationAdd := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          change (1 : (Spacetime →L[ℝ] Spacetime)ˣ) = 1 * 1
          simp
        · change x + y = y + x
          exact add_comm x y }

end YangMillsCountermodel

namespace YangMillsCountermodel

open MeasureTheory
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

def zeroH : HilbertSpace where
  carrier := EuclideanSpace ℂ (Fin 0)

def zeroLabels : FieldLabels where
  carrier := ℂ

private instance : Subsingleton zeroH.carrier := by
  change Subsingleton (EuclideanSpace ℂ (Fin 0))
  constructor
  intro a b
  ext i
  exact Fin.elim0 i

private theorem operator_eq (A B : zeroH.Operator) : A = B := by
  ext x
  exact Subsingleton.elim _ _

private def zeroFields : FieldSystem zeroH zeroLabels where
  domain := ⊤
  vacuum := 0
  field := 0

private def idTranslations : TranslationAction zeroH where
  operator _ := ContinuousLinearMap.id ℂ _
  identity := rfl
  add _ _ := operator_eq _ _
  unitary _ _ := rfl
  stronglyContinuous _ := continuous_const

private def zeroEnergy : EnergyMomentumMeasure zeroH where
  projection _ := 0
  empty := rfl
  univ := operator_eq _ _
  intersection _ _ := operator_eq _ _
  selfAdjoint _ := operator_eq _ _
  countablyAdditive _ _ _ _ := by simp
  diagonal _ := 0
  finite _ := inferInstance
  diagonalIdentity _ _ := by simp [Measure.real]

private def zeroTheory (action : PoincareAction zeroH zeroLabels) :
    WightmanTheory zeroH zeroLabels where
  fields := zeroFields
  adjointLabel := 0
  translations := idTranslations
  energyMomentum := zeroEnergy
  poincare := action
  translationCompatibility _ := operator_eq _ _

private def zeroHierarchy {g : GaugeGroup} (C : WilsonFamily g)
    (action : PoincareAction zeroH zeroLabels) : Hierarchy C where
  H := zeroH
  labels := zeroLabels
  theory := zeroTheory action
  Field := fun _ => ℂ
  toLabel _ := 0
  project _ := ⟨0, 0⟩
  Character := PUnit
  characterSets := PUnit.instMeasurableSpace
  characterBorel := ⟨borel_eq_top_of_discrete.symm⟩
  phaseMeasure := 0
  selected := PUnit.unit
  correlation _ _ _ := 0
  continuation _ _ _ := 0
  Channel := fun _ => Fin 0
  actor _ _ := 0
  coefficient _ _ _ _ _ := 0
  centeredTrace := 0

theorem noGapModel {g : GaugeGroup} (C : WilsonFamily g)
    (action : PoincareAction zeroH zeroLabels) :
    ∃ T : Hierarchy C, ¬ PositiveFiniteMassGap T.theory := by
  refine ⟨zeroHierarchy C action, ?_⟩
  rintro ⟨_, _, _, _, _, hnonzero⟩
  exact hnonzero (operator_eq _ _)

end YangMillsCountermodel

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open YangMillsCountermodel

/-- A zero spectral hierarchy obeys all raw constructor fields required by H2. -/
theorem OMA.disproof : ¬ (OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H2) := by
  intro h
  obtain ⟨T, hT⟩ := noGapModel trivialWilson (trivialPoincare zeroH zeroLabels)
  apply hT
  apply h trivialGauge trivialWilson T
  exact ⟨1, 100, 1, by norm_num, by norm_num, by norm_num, by
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)
    linarith⟩

example : ¬ OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H2 := OMA.disproof

#print axioms OMA.disproof
