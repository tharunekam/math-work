import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2
import Mathlib

noncomputable section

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
  characterSets := borel PUnit
  characterBorel := ⟨rfl⟩
  phaseMeasure := by
    letI : MeasurableSpace PUnit := borel PUnit
    exact 0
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
