import W868Draft.TriangleMultiplicity

namespace W868.TriangleBlocks

open SimpleGraph

/-- Keep the edges contained in more than continuum many triangles. -/
def derivative {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ Nonempty (G.commonNeighbors x y ↪ (ℕ → Bool))
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [G.commonNeighbors_symm y x]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def removed {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Nonempty (G.commonNeighbors x y ↪ (ℕ → Bool))
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [G.commonNeighbors_symm y x]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem removed_cover {V : Type*} (G : SimpleGraph V) :
    Erdos595.IsCountableUnionOfTriangleFree (removed G) := by
  apply cover_of_few_triangles
  intro x y h
  obtain ⟨f⟩ := h.2
  let incl : (removed G).commonNeighbors x y ↪ G.commonNeighbors x y :=
    ⟨fun z => ⟨z.val,z.property.1.1,z.property.2.1⟩, fun _ _ e => Subtype.ext (congrArg (fun p : G.commonNeighbors x y => p.val) e)⟩
  exact ⟨incl.trans f⟩

private def stageStep {I V : Type*} [LT I] (G : SimpleGraph V)
    (i : I) (D : ∀ j : I, j < i → SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∀ j hj, (derivative (D j hj)).Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun j hj => (h.2 j hj).symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- At the first index the stage is G. Each later stage intersects the
derivatives of all preceding stages, taking the usual intersection at limits. -/
noncomputable def stage {I V : Type*} [LinearOrder I] [WellFoundedLT I]
    (G : SimpleGraph V) (i : I) : SimpleGraph V :=
  wellFounded_lt.fix (C := fun _ : I => SimpleGraph V) (stageStep G) i

theorem stage_adj {I V : Type*} [LinearOrder I] [WellFoundedLT I] (G : SimpleGraph V)
    (i : I) (x y : V) : (stage G i).Adj x y ↔
      G.Adj x y ∧ ∀ j < i, (derivative (stage G j)).Adj x y := by
  unfold stage
  rw [WellFounded.fix_eq]
  rfl

/-- Every edge of G missing at a stage was removed in a strictly earlier
stage. This also accounts for limit stages. -/
private theorem first_removal {I V : Type*} [LinearOrder I] [WellFoundedLT I] (G : SimpleGraph V)
    (x y : V) (edge : G.Adj x y) (i : I) (absent : ¬(stage G i).Adj x y) :
    ∃ j < i, (removed (stage G j)).Adj x y := by
  classical
  induction i using (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).induction with
  | h i ih =>
    have bad : ¬ ∀ j < i, (derivative (stage G j)).Adj x y :=
      fun good => absent ((stage_adj G i x y).mpr ⟨edge,good⟩)
    obtain ⟨j,hj₀⟩ := not_forall.mp bad
    obtain ⟨ji,hj⟩ := Classical.not_imp.mp hj₀
    by_cases alive : (stage G j).Adj x y
    · refine ⟨j,ji,alive,?_⟩
      exact Classical.byContradiction (fun large => hj ⟨alive,large⟩)
    · obtain ⟨k,kj,early⟩ := ih j ji alive
      exact ⟨k,kj.trans ji,early⟩

/-- Countable-colour Ramsey behaviour survives every stage with countably
many predecessors in any well-order, including every countable ordinal. -/
theorem ramsey_survives_countable_stage {I V : Type*} [LinearOrder I] [WellFoundedLT I]
    (G : SimpleGraph V) (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G)
    (i : I) [Countable (Set.Iio i)] :
    ¬ Erdos595.IsCountableUnionOfTriangleFree (stage G i) := by
  classical
  intro finalCover
  apply hard
  let part : Option (Set.Iio i) → SimpleGraph V
    | none => stage G i
    | some j => removed (stage G j.val)
  obtain ⟨idx, onto⟩ := exists_surjective_nat (Option (Set.Iio i))
  apply cover_of_countable_layers G (fun n => part (idx n))
  · intro x y e
    by_cases h : (stage G i).Adj x y
    · obtain ⟨n,en⟩ := onto none
      exact ⟨n,by simpa only [en,part] using h⟩
    · obtain ⟨j,ji,early⟩ := first_removal G x y e i h
      obtain ⟨n,en⟩ := onto (some ⟨j,ji⟩)
      exact ⟨n,by simpa only [en,part] using early⟩
  · intro n
    cases eq : idx n with
    | none => exact finalCover
    | some j => exact removed_cover _

end W868.TriangleBlocks

#print axioms W868.TriangleBlocks.stage_adj
#print axioms W868.TriangleBlocks.ramsey_survives_countable_stage
