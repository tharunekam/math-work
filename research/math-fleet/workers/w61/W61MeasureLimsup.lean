import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! A positive uniform lower bound on measurable events passes to a measurable
set of outcomes where infinitely many of the events occur. -/

namespace W61MeasureLimsup

open MeasureTheory Set
open scoped ENNReal

/-- Continuity from above supplies a measurable event of mass at least ε
whose outcomes belong to arbitrarily late members of the given sequence. -/
theorem exists_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ → Set Ω) (hm : ∀ n, MeasurableSet (E n)) (ε : ℝ≥0∞)
    (hε : ∀ n, ε ≤ μ (E n)) :
    ∃ B : Set Ω, MeasurableSet B ∧ ε ≤ μ B ∧
      ∀ x ∈ B, ∀ m : ℕ, ∃ n ≥ m, x ∈ E n := by
  let tail (m : ℕ) : Set Ω := ⋃ n : {j : ℕ // m ≤ j}, E n.val
  have measurable (m : ℕ) : MeasurableSet (tail m) :=
    MeasurableSet.iUnion fun n => hm n.val
  have decreasing : Antitone tail := by
    intro i j hij x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨n.val, hij.trans n.property⟩, hn⟩
  have lower (m : ℕ) : ε ≤ μ (tail m) :=
    (hε m).trans (measure_mono (fun _ hx => mem_iUnion.mpr ⟨⟨m, le_rfl⟩, hx⟩))
  refine ⟨⋂ m, tail m, MeasurableSet.iInter measurable, ?_, ?_⟩
  · rw [decreasing.measure_iInter (fun m => (measurable m).nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩]
    exact le_iInf lower
  · intro x hx m
    obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hx m)
    exact ⟨n.val, n.property, hn⟩

end W61MeasureLimsup
