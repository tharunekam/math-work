/- SPDX-License-Identifier: Apache-2.0 -/
import W19NeighborhoodGrids
import W19TransversalGrid

/-! Proper uniform ordinal bounds on pairwise common neighborhoods suffice
at ω^(ω^ω), without a triangle assumption. In a countergraph the internal
codegree ranks must be cofinal on every suborder of full type. -/
namespace W19UniformCodegree
open Ordinal Set W19OmegaRows W19BlockResidual W19NeighborhoodGrids

theorem independent (g : SimpleGraph Carrier) (θ : Ordinal.{0}) (small : θ < target)
    (bound : ∀ v w : Carrier, v ≠ w → typeLT (g.commonNeighbors v w) ≤ θ) :
    ∃ I : Set Carrier, g.IsIndepSet I ∧ typeLT I = target := by
  classical
  by_contra! no
  have omega : (ω : Ordinal.{0}) < target := by
    have eq : rank 0 = ω := by simp [rank]
    exact eq ▸ rank_lt_target 0
  obtain ⟨m,hm⟩ : ∃ m : ℕ, max θ (ω : Ordinal.{0}) < rank m := by
    by_contra! limit
    exact (not_le_of_gt (max_lt small omega)) (cofinal _ limit)
  have wide := (le_max_right θ (ω : Ordinal.{0})).trans_lt hm
  obtain ⟨q⟩ := build g m wide no
  have : Countable Carrier := inferInstanceAs (Countable (Σ n : ℕ, Nest ℕ n))
  have : Nonempty Carrier := ⟨row 0 0⟩
  obtain ⟨f,hf⟩ := W19TransversalGrid.select (type_toType (rank m)) g q.point q.strict
    (fun i => q.center (height i)) q.neighbor (by
      intro i j x
      exact (bound _ _ (q.off j x (height i)).symm).trans_lt ((le_max_left _ _).trans_lt hm))
  let chosen (i : Carrier) := q.point i (f i)
  let I := range chosen
  apply no I _ (le_antisymm ((type_set_le I).trans_eq carrier_type) (cofinal _ ?_))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hf i j
  · intro n
    let insert (x : Nest ℕ n) : I := ⟨chosen (row n x),mem_range_self _⟩
    have inc : StrictMono insert := fun _ _ h => q.ordered n _ _ h _ _
    exact (level_type n).ge.trans (W19NeighborhoodPruning.monoBound insert inc)

/-- In every prescribed full suborder, a graph has a full independent
subset or some pair there has internal common-neighbor order type above
any specified proper bound. -/
theorem local_alternative {V : Type} [LinearOrder V] [WellFoundedLT V]
    (g : SimpleGraph V) (S : Set V) (room : target ≤ typeLT S)
    (θ : Ordinal.{0}) (small : θ < target) :
    (∃ I ⊆ S, g.IsIndepSet I ∧ typeLT I = target) ∨
    ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ θ < typeLT (S ∩ g.commonNeighbors v w : Set V) := by
  classical
  by_cases yes : ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ θ < typeLT (S ∩ g.commonNeighbors v w : Set V)
  · exact Or.inr yes
  push Not at yes
  obtain ⟨f⟩ := type_le_iff'.mp (carrier_type.le.trans room)
  let into : Carrier ↪o S := OrderEmbedding.ofStrictMono f (fun _ _ h => f.map_rel_iff.mpr h)
  let e : Carrier ↪o V := into.trans (OrderEmbedding.subtype (· ∈ S))
  let graph := g.comap e
  have bound (v w : Carrier) (ne : v ≠ w) : typeLT (graph.commonNeighbors v w) ≤ θ := by
    let toAmbient (x : graph.commonNeighbors v w) : (S ∩ g.commonNeighbors (e v) (e w) : Set V) :=
      ⟨e x.val,(into x.val).property,x.property⟩
    exact (W19NeighborhoodPruning.monoBound toAmbient (fun _ _ h => e.strictMono h)).trans
      (yes _ (into v).property _ (into w).property (fun eq => ne (e.injective eq)))
  obtain ⟨I,hi,hT⟩ := independent graph θ small bound
  obtain ⟨hImage,hType⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g hi
  refine Or.inl ⟨e '' I,?_,hImage,hType.trans hT⟩
  rintro _ ⟨x,_,rfl⟩
  exact (into x).property

/-- An induced K_{2,ω} is compulsory in every triangle-free countergraph
at this ordinal, even when the finite codegrees are unbounded. -/
theorem common_infinite {V : Type} [LinearOrder V] [WellFoundedLT V]
    (g : SimpleGraph V) (S : Set V) (room : target ≤ typeLT S)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ target) :
    ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ (S ∩ g.commonNeighbors v w : Set V).Infinite := by
  have omega : (ω : Ordinal.{0}) < target := by
    have eq : rank 0 = ω := by simp [rank]
    exact eq ▸ rank_lt_target 0
  obtain ⟨I,hI,hi,hT⟩|⟨v,hv,w,hw,ne,large⟩ := local_alternative g S room ω omega
  · exact (noFull I hI hi hT).elim
  · refine ⟨v,hv,w,hw,ne,?_⟩
    intro finite
    let := finite.fintype
    exact (not_lt_of_ge ((type_fintype _).le.trans
      (natCast_lt_omega0 (Fintype.card _)).le)) large
end W19UniformCodegree
