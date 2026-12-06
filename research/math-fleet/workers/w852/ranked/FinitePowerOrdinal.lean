import FinitePowers
import FormalConjectures.ErdosProblems.«601»

/-! Transport a full self-embedding of an independent set to the registered ordinal statement. -/

namespace OrdinalRay

open Ordinal SimpleGraph

theorem ordinal_of_full_copy {X : Type} (r : X → X → Prop) [IsWellOrder X r]
    (α : Ordinal.{0}) (value : Ordinal.type r = α)
    (copy : ∀ (G : SimpleGraph X), ¬ HasRay G →
      ∃ S : Set X, G.IsIndepSet S ∧ ∃ f : r ↪r r, ∀ x, f x ∈ S) :
    Erdos601.HasPathOrIndepSetOfType.{0} α := by
  classical
  intro G
  obtain ⟨e⟩ := Ordinal.type_eq.mp (value.trans (Ordinal.type_toType α).symm)
  let P := G.comap e
  by_cases hr : HasRay P
  · obtain ⟨f, inj, adj⟩ := hr
    exact Or.inl ⟨fun n => e (f n), e.injective.comp inj, adj⟩
  obtain ⟨S, independent, grow, inside⟩ := copy P hr
  let T : Set α.ToType := e '' S
  have independent' : G.IsIndepSet T := by
    apply (isIndepSet_iff G).2
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact independent hx hy (fun h => ne (congrArg e h))
  let embed : r ↪r (fun a b : T => a < b) :=
    { toEmbedding :=
        { toFun := fun x => ⟨e (grow x), ⟨grow x, inside x, rfl⟩⟩
          inj' := fun _ _ h => grow.injective (e.injective (congrArg Subtype.val h)) }
      map_rel_iff' := by
        intro x y
        change e (grow x) < e (grow y) ↔ r x y
        exact e.map_rel_iff.trans grow.map_rel_iff }
  exact Or.inr ⟨T, independent', le_antisymm
    ((Ordinal.type_set_le _).trans (Ordinal.type_toType _).le)
    (by simpa only [value] using embed.ordinal_type_le)⟩

/-- All finite nonzero powers of omega satisfy the original path-or-independent-set
predicate for arbitrary simple graphs, with the inherited ordinal order. -/
theorem at_omega_pow_succ (n : ℕ) :
    Erdos601.HasPathOrIndepSetOfType.{0} (ω ^ (n+1)) := by
  apply ordinal_of_full_copy (FinitePowers.order n) _ (FinitePowers.order_type n)
  intro G hr
  obtain ⟨S, independent, large⟩ := FinitePowers.independent_large n G hr
  exact ⟨S, independent, FinitePowers.full_copy n S large⟩

end OrdinalRay

#print axioms OrdinalRay.ordinal_of_full_copy
#print axioms OrdinalRay.at_omega_pow_succ
