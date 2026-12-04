import GhostDisintegration
import ExponentialBoard

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostColumnMeasure
open WastlundGhostVolume WastlundExponentialBoard

variable {I J : Type*} [Fintype I] [Fintype J]

abbrev coord (e : I ≃ J) : (I → ℝ) ≃ᵐ (J → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e

theorem evalCoord (e : I ≃ J) (v : I → ℝ) (i : I) : coord e v (e i) = v i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ) e v i

theorem cubePreserving (e : I ≃ J) (B : ℝ) :
    MeasurePreserving (coord e) ((volume : Measure (I → ℝ)).restrict (cube I B))
      ((volume : Measure (J → ℝ)).restrict (cube J B)) := by
  have hm := volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) e
  have hp : (coord e) ⁻¹' cube J B = cube I B := by
    ext v
    constructor
    · rintro ⟨h0,hB⟩
      exact ⟨fun i => by simpa only [evalCoord] using h0 (e i),
        fun i => by simpa only [evalCoord] using hB (e i)⟩
    · rintro ⟨h0,hB⟩
      constructor
      · intro j
        obtain ⟨i,rfl⟩ := e.surjective j
        simpa only [evalCoord] using h0 i
      · intro j
        obtain ⟨i,rfl⟩ := e.surjective j
        simpa only [evalCoord] using hB i
  rw [← hp]
  exact hm.restrict_preimage measurableSet_Icc

theorem cubeReindex (e : I ≃ J) (B : ℝ) (F : (J → ℝ) → ℂ) :
    (∫ v in cube J B, F v) = ∫ v in cube I B, F (coord e v) := by
  have h := (cubePreserving e B).map_eq
  rw [← h, integral_map_equiv]

theorem rowPreserving (n : ℕ) (e : Fin n ≃ Fin n) :
    MeasurePreserving (coord e) (rowLaw n) (rowLaw n) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  exact measurePreserving_piCongrLeft (fun _ : Fin n => expMeasure (1:ℝ)) e

theorem boardPreserving (m n : ℕ) (e : Fin n ≃ Fin n) :
    MeasurePreserving (fun a : Fin m → Fin n → ℝ => fun r => coord e (a r))
      (boardLaw m n) (boardLaw m n) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  exact measurePreserving_pi (fun _ : Fin m => rowLaw n) (fun _ : Fin m => rowLaw n)
    (fun _ => rowPreserving n e)

end WastlundGhostColumnMeasure
