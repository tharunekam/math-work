import MappedTree
import Mathlib.SetTheory.Ordinal.Arithmetic
import FormalConjectures.ErdosProblems.«601»

/-! Well-founded tree presentations that detect subsets of full ordinal order type. -/

namespace OrdinalRay

open Ordinal SimpleGraph

/-- The label is injective on each leaf. A positive inverse image forces the
subset to have the entire order type, even if separate branches overlap. -/
structure OrdinalModel (α : Ordinal.{0}) where
  tree : RankTree
  label : tree.Point → α.ToType
  proper : tree.leafInj label
  full : ∀ S : Set α.ToType, tree.Positive (label ⁻¹' S) → α ≤ typeLT S

namespace OrdinalModel

theorem partition {α : Ordinal.{0}} (P : OrdinalModel α) :
    Erdos601.HasPathOrIndepSetOfType α := by
  classical
  intro G
  by_cases hr : HasRay G
  · exact Or.inl hr
  obtain ⟨S, independent, positive⟩ :=
    RankTree.Mapped.independent_positive P.tree P.label P.proper G hr
  exact Or.inr ⟨S, independent, le_antisymm
    ((Ordinal.type_set_le _).trans (Ordinal.type_toType _).le) (P.full S positive)⟩

private theorem preimage_type_le {α β : Ordinal.{0}}
    (e : (fun a b : α.ToType => a < b) ↪r (fun a b : β.ToType => a < b))
    (S : Set β.ToType) : typeLT (e ⁻¹' S) ≤ typeLT S := by
  let f : (fun a b : (e ⁻¹' S) => a < b) ↪r (fun a b : S => a < b) :=
    { toEmbedding :=
        { toFun := fun x => ⟨e x.val, x.property⟩
          inj' := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)) }
      map_rel_iff' := by
        intro x y
        exact e.map_rel_iff }
  exact f.ordinal_type_le

/-- Countable cofinal limits of represented orders are represented. Each
subsequence indexed by an infinite set must still be cofinal in the limit. -/
noncomputable def cofinal {α : Ordinal.{0}} (β : ℕ → Ordinal.{0})
    (P : ∀ n, OrdinalModel (β n)) (bound : ∀ n, β n ≤ α)
    (cofinality : ∀ A : Set ℕ, A.Infinite → ∀ γ : Ordinal.{0}, (∀ n ∈ A, β n ≤ γ) → α ≤ γ) :
    OrdinalModel α := by
  classical
  have embeds (n : ℕ) : Nonempty
      ((fun a b : (β n).ToType => a < b) ↪r (fun a b : α.ToType => a < b)) := by
    apply Ordinal.type_le_iff'.mp
    simpa only [Ordinal.type_toType] using bound n
  let e (n : ℕ) := (embeds n).some
  refine
    { tree := .node (fun n => (P n).tree)
      label := fun x => e x.1 ((P x.1).label x.2)
      proper := ?_
      full := ?_ }
  · intro n
    exact (P n).tree.leafInj_comp (P n).label (e n).toEmbedding (P n).proper
  · intro S positive
    let A := {n : ℕ | (P n).tree.Positive ((P n).label ⁻¹' ((e n) ⁻¹' S))}
    have many : A.Infinite := positive
    apply cofinality A many _
    intro n hn
    exact ((P n).full ((e n) ⁻¹' S) hn).trans (preimage_type_le (e n) S)

end OrdinalModel
end OrdinalRay

#print axioms OrdinalRay.OrdinalModel.partition
#print axioms OrdinalRay.OrdinalModel.cofinal
