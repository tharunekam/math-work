/- SPDX-License-Identifier: Apache-2.0
On every countable additively indecomposable ordinal, a triangle-free graph
without an actual infinite half-graph has an independent set of the full order type.
-/
import W19StableTreeFilters
import W19FairPruning
import W19PersistentOrdinalTree
import W19InducedHalfGraph
namespace W19StableOrdinalRamsey
open Ordinal Set W19PrefixTree W19StableTreeFilters W19PersistentOrdinalTree W19StableUltrafilter
universe u
noncomputable section

theorem large {V : Type u} (K : Set (Node V))
    (many : ∀ p∈K,branch p → ∃ h : ℕ→ℕ,StrictMono h ∧ ∀ n,child p (h n)∈K) :
    ∀ (t : Tree) (j : Leaf t→V),NoEmpty t → (⟨t,j⟩ : Node V)∈K → Large t (j ⁻¹' leaves K) := by
  intro t
  induction t with
  | empty => intro _ impossible; exact impossible.elim
  | leaf =>
    intro j _ mem
    have eq : (⟨.leaf,j⟩ : Node V)=tip (j PUnit.unit) := by
      congr 1
    change tip (j PUnit.unit) ∈ K
    rw [← eq]
    exact mem
  | node c ih =>
    intro j valid mem
    obtain ⟨h,asc,chosen⟩ := many ⟨.node c,j⟩ mem trivial
    apply (Set.infinite_range_of_injective asc.injective).mono
    rintro _ ⟨n,rfl⟩
    exact ih (h n) (fun x=>j (toLex ⟨h n,x⟩)) (valid (h n)) (chosen n)

theorem in_tree {V : Type u} (t : Tree) (valid : NoEmpty t) (j : Leaf t→V) (base : V)
    (G : SimpleGraph V) (free : G.CliqueFree 3) (no : ¬Half G) :
    ∃ I : Set V,G.IsIndepSet I ∧ Large t (j ⁻¹' I) := by
  obtain ⟨K,root,all,many⟩ := W19FairPruning.selectSet (⟨t,j⟩ : Node V) branch child
    (Compatible G base) (compatible_refl G base free) (compatible_symm G base no) (localChoice G base)
  exact ⟨leaves K,independent G base K all,large K many t j valid root⟩

theorem stable (δ : Ordinal.{0}) (hc : δ.card≤Cardinal.aleph0) (G : SimpleGraph (ω^δ).ToType)
    (free : G.CliqueFree 3) (no : ¬Half G) :
    ∃ I : Set (ω^δ).ToType,G.IsIndepSet I ∧ typeLT I=ω^δ := by
  classical
  obtain ⟨t,valid,_,ord,persistent⟩ := representsNE δ hc
  let α := (ω : Ordinal.{0})^δ
  let e : Leaf t ≃o α.ToType := OrderIso.ofRelIsoLT
    (Ordinal.type_eq.mp (ord.trans (type_toType α).symm)).some
  obtain ⟨base⟩ : Nonempty α.ToType := (type_ne_zero_iff_nonempty (r:=LT.lt)).mp
    (by rw [type_toType];exact opow_ne_zero _ omega0_ne_zero)
  obtain ⟨I,ind,full⟩ := in_tree t valid e base G free no
  let f (v : e ⁻¹' I) : I := ⟨e v.val,v.property⟩
  refine ⟨I,ind,le_antisymm ((type_set_le _).trans (type_toType α).le) ?_⟩
  exact (persistent _ full).ge.trans
    (W19NeighborhoodPruning.monoBound f (fun _ _ h=>e.strictMono h))

theorem alternative (δ : Ordinal.{0}) (hc : δ.card≤Cardinal.aleph0) (G : SimpleGraph (ω^δ).ToType)
    (free : G.CliqueFree 3) :
    (∃ I : Set (ω^δ).ToType,G.IsIndepSet I ∧ typeLT I=ω^δ) ∨ Nonempty (W19InducedHalfGraph.ladder ↪g G) := by
  by_cases has : Half G
  · exact Or.inr (W19InducedHalfGraph.induced G free has)
  · exact Or.inl (stable δ hc G free has)
end
end W19StableOrdinalRamsey
