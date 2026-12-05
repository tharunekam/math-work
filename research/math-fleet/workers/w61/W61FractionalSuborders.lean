import W61FractionalRamsey
import W61ColorableMarginals

/-! A graph on a countable omega power has no full independent suborder
exactly when its finite fractional chromatic numbers are unbounded on
every full suborder. -/

namespace W61FractionalSuborders

open Cardinal Ordinal Set W61FractionalCompact
open scoped ENNReal

universe u

/-- Fractional unboundedness must persist on each full suborder. -/
theorem hereditary_iff {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V]
    {a : Ordinal.{u}} (hc : a.card ≤ ℵ₀) (hV : typeLT V = ω ^ a) (G : SimpleGraph V) :
    (∀ I : Set V, G.IsIndepSet I → typeLT I ≠ typeLT V) ↔
      ∀ S : Set V, typeLT S = typeLT V → ∀ ε : ℝ≥0∞, 0 < ε →
        ¬FiniteMarginals (G.induce S) ε := by
  constructor
  · intro no S full ε pos cover
    obtain ⟨J, ind, rank⟩ := W61FractionalRamsey.independent_of_finite_marginals
      hc (full.trans hV) (G.induce S) ε pos cover
    let f (x : J) : V := x.val.val
    let I := Set.range f
    have independent : G.IsIndepSet I := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      exact ind x.property y.property (fun eq => hxy (congrArg Subtype.val eq))
    let lift (x : J) : I := ⟨f x, x, rfl⟩
    have lower : typeLT J ≤ typeLT I :=
      W19NeighborhoodPruning.monoBound lift (fun _ _ less => less)
    exact no I independent (le_antisymm (type_set_le I) ((rank.trans full).ge.trans lower))
  · intro unbounded I independent full
    have colorable : (G.induce I).Colorable 1 := by
      refine ⟨SimpleGraph.Coloring.mk (fun _ : I => (0 : Fin 1)) ?_⟩
      intro x y adj
      have edge : G.Adj x.val y.val := adj
      exact (independent x.property y.property edge.ne edge).elim
    exact unbounded I full ((↑(1 : ℕ) : ℝ≥0∞)⁻¹) (by norm_num)
      (finiteMarginals_of_colorable (G.induce I) colorable)

end W61FractionalSuborders
