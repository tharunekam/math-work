import W61OrdinalProbability
import W61FractionalCompact
import W19OrdinalCoreNarrow
import W19OrdinalFrontier

/-! Finite fractional coloring constraints on a counterexample to the ordinal Ramsey relation. -/

namespace W61FractionalRamsey
open Cardinal Ordinal Set MeasureTheory W61FractionalCompact
open scoped ENNReal
universe u

/-- Uniform finite marginal certificates force a full-order independent set. -/
theorem independent_of_finite_marginals {V : Type u} [LinearOrder V] [WellFoundedLT V]
    [Countable V] {a : Ordinal.{u}} (hc : a.card ≤ ℵ₀) (hV : typeLT V = ω ^ a)
    (G : SimpleGraph V) (ε : ℝ≥0∞) (pos : 0 < ε) (cover : FiniteMarginals G ε) :
    ∃ I : Set V, G.IsIndepSet I ∧ typeLT I = typeLT V := by
  obtain ⟨μ, marginals⟩ := exists_probability G ε cover
  obtain ⟨C, _, mass, rank⟩ := W61OrdinalProbability.omega_power (μ : Measure (Sample G)) ε a hc
    (event G) (event_measurable G) marginals hV.ge
  obtain ⟨t, ht⟩ := MeasureTheory.nonempty_of_measure_ne_zero (pos.trans_le mass).ne'
  let I : Set V := {x | t ∈ event G x}
  refine ⟨I, ?_, le_antisymm (type_set_le _) (hV.trans_le (rank t ht))⟩
  intro x hx y hy _ adj
  exact t.property x y adj ⟨hx, hy⟩

/-- For a countable omega power, it suffices to treat triangle-free graphs that
fail every positive uniform finite marginal bound. -/
theorem reduce_to_unbounded (a : Ordinal.{u}) (hc : a.card ≤ ℵ₀)
    :
    OrdinalCardinalRamsey (ω ^ a) (ω ^ a) 3 ↔
      ∀ G : SimpleGraph ((ω : Ordinal.{u}) ^ a).ToType, G.CliqueFree 3 →
        (∀ ε : ℝ≥0∞, 0 < ε → ¬ FiniteMarginals G ε) →
        ∃ I, G.IsIndepSet I ∧ typeLT I = ω ^ a := by
  have : Countable ((ω : Ordinal.{u}) ^ a).ToType :=
    Cardinal.mk_le_aleph0_iff.mp ((Cardinal.mk_toType _).le.trans
      ((W19OrdinalFrontier.countable_omega_power_iff a).mpr hc))
  rw [W19OrdinalCoreNarrow.ordinalCardinalRamsey_triangle_iff]
  constructor
  · exact fun h G free _ => h G free
  · intro h G free
    by_cases uniform : ∃ ε : ℝ≥0∞, 0 < ε ∧ FiniteMarginals G ε
    · obtain ⟨ε, pos, cover⟩ := uniform
      obtain ⟨I, ind, rank⟩ := independent_of_finite_marginals hc (type_toType _) G ε pos cover
      exact ⟨I, ind, rank.trans (type_toType _)⟩
    · exact h G free (fun ε pos cover => uniform ⟨ε, pos, cover⟩)

end W61FractionalRamsey
