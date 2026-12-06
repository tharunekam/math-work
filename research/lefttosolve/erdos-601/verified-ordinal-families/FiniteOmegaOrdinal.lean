import FiniteRayColumns
import LexColumns
import FormalConjectures.ErdosProblems.«601»

/-! The registered graph partition property at finite multiples of omega. -/

namespace OrdinalRay

open Ordinal SimpleGraph

/-- Every graph on omega times a finite ordinal contains a simple ray or an
independent subset of its full inherited order type. Vertex degrees are unrestricted. -/
theorem at_omega_times_nat (k : ℕ) : Erdos601.HasPathOrIndepSetOfType.{0} (ω * k) := by
  classical
  intro G
  let L := Prod.Lex (fun i j : Fin k => i < j) (fun n m : ℕ => n < m)
  have hL : Ordinal.type L = ω * k := by
    change Ordinal.type (Prod.Lex (fun i j : Fin k => i < j) (fun n m : ℕ => n < m)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_nat_lt, Ordinal.type_fin]
  obtain ⟨e⟩ := Ordinal.type_eq.mp (hL.trans (Ordinal.type_toType (ω*k)).symm)
  let P : SimpleGraph (Fin k × ℕ) := G.comap e
  obtain ray | ⟨S, hi, abundant⟩ := ray_or_finite_columns k P
  · obtain ⟨f, inj, adj⟩ := ray
    exact Or.inl ⟨fun n => e (f n), e.injective.comp inj, adj⟩
  obtain ⟨grow, inside⟩ := lex_embedding_in_columns S abundant
  let T : Set (ω*k).ToType := e '' S
  have independent : G.IsIndepSet T := by
    apply (isIndepSet_iff G).2
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact hi hx hy (fun h => ne (congrArg e h))
  have bounded : typeLT T ≤ ω*k := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
  let intoT : L ↪r (fun x y : T => x < y) :=
    { toEmbedding :=
        { toFun := fun x => ⟨e (grow x), ⟨grow x, inside x, rfl⟩⟩
          inj' := fun _ _ he => grow.injective (e.injective (congrArg Subtype.val he)) }
      map_rel_iff' := by
        intro x y
        change e (grow x) < e (grow y) ↔ L x y
        exact e.map_rel_iff.trans grow.map_rel_iff }
  exact Or.inr ⟨T, independent, le_antisymm bounded (by
    simpa only [hL] using intoT.ordinal_type_le)⟩

end OrdinalRay

#print axioms OrdinalRay.at_omega_times_nat
