import W61FractionalRamsey
import W61ColorableMarginals

/-! Classification for countable carriers and triangle-free graphs with a uniform
finite fractional coloring bound. The two-color necessity argument follows the
order embedding in the predecessor's W19StableClassification.necessary. -/

namespace W61FractionalClassification
open Cardinal Ordinal Set W61FractionalCompact
open scoped ENNReal
universe u

/-- The restriction on the graph is the existence of a positive uniform marginal. -/
def Property (α : Ordinal.{u}) : Prop :=
  ∀ G : SimpleGraph α.ToType, G.CliqueFree 3 →
    (∃ ε : ℝ≥0∞, 0 < ε ∧ FiniteMarginals G ε) →
    ∃ I : Set α.ToType, G.IsIndepSet I ∧ typeLT I = α

private def cut {V : Type u} (c : V → Fin 2) : SimpleGraph V where
  Adj x y := c x ≠ c y
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩

private theorem necessary (α : Ordinal.{u}) (prop : Property α) : IsPrincipal (· + ·) α := by
  classical
  rw [isPrincipal_add_iff_add_self_lt]
  intro b hb
  by_contra! big
  let X := ULift.{u} (Fin 2) ×ₗ b.ToType
  have length : typeLT (ULift.{u} (Fin 2)) = 2 := by rw [type_fintype]; simp
  have ht : typeLT X = b + b := by
    let e : ((· < ·) : X → X → Prop) ≃r Prod.Lex
        ((· < ·) : ULift.{u} (Fin 2) → _ → Prop) ((· < ·) : b.ToType → _ → Prop) :=
      ⟨ofLex, Iff.rfl⟩
    rw [e.ordinalType_congr, type_prod_lex, length, type_toType, Ordinal.mul_two]
  obtain ⟨f⟩ := type_le_iff'.mp ((type_toType α).le.trans (big.trans ht.ge))
  let c (x : α.ToType) : Fin 2 := (ofLex (f x)).1.down
  have col : (cut c).Colorable 2 := ⟨⟨c, fun adj => adj⟩⟩
  obtain ⟨I,ind,full⟩ := prop (cut c) (col.cliqueFree (by decide))
    ⟨(2 : ℝ≥0∞)⁻¹, by norm_num, finiteMarginals_of_colorable (cut c) col⟩
  let g (x : I) : b.ToType := (ofLex (f x.val)).2
  have asc : StrictMono g := by
    intro x y lt
    have eq : c x.val = c y.val := by
      by_contra ne
      exact ind x.property y.property (ne_of_lt lt : x.val ≠ y.val) ne
    have le : f x.val < f y.val := f.map_rel_iff.mpr lt
    rcases Prod.Lex.lt_iff.mp le with h | h
    · exact (ne_of_lt h (ULift.ext _ _ eq)).elim
    · exact h.2
  exact hb.not_ge (full.ge.trans ((W19NeighborhoodPruning.monoBound g asc).trans (type_toType b).le))

/-- This restricted property characterizes the additively principal countable ordinals. -/
theorem classification (α : Ordinal.{u}) (hc : α.card ≤ ℵ₀) :
    Property α ↔ IsPrincipal (· + ·) α := by
  refine ⟨necessary α, ?_⟩
  intro hp
  rcases isPrincipal_add_iff_zero_or_omega0_opow.mp hp with rfl | ⟨δ,rfl⟩
  · intro G _ _
    exact ⟨∅, by simp, by simp⟩
  intro G _ ⟨ε,pos,cover⟩
  have : Countable ((ω : Ordinal.{u}) ^ δ).ToType :=
    Cardinal.mk_le_aleph0_iff.mp ((Cardinal.mk_toType _).le.trans hc)
  obtain ⟨I,ind,rank⟩ := W61FractionalRamsey.independent_of_finite_marginals
    ((W19OrdinalFrontier.countable_omega_power_iff δ).mp hc) (type_toType _) G ε pos cover
  exact ⟨I,ind,rank.trans (type_toType _)⟩

end W61FractionalClassification
