import LocallyFiniteColumns
import LexColumns
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Nat.Nth
import FormalConjectures.ErdosProblems.«601»

/-! Order embeddings of independent column sets into ordinal blocks. -/

namespace OrdinalRay

open Ordinal SimpleGraph

/-- For every limit ordinal, a graph with finite vertex degrees contains an
independent set of the full order type; this includes the independence frontier. -/
theorem full_order_type_of_locally_finite (a : Ordinal.{0}) (ha : Order.IsSuccLimit a)
    (G : SimpleGraph a.ToType) (hfin : ∀ x, (G.neighborSet x).Finite) :
    ∃ S : Set a.ToType, G.IsIndepSet S ∧ typeLT S = a := by
  classical
  obtain ⟨b, rfl⟩ := (Ordinal.isSuccPrelimit_iff_omega0_dvd.mp ha.isSuccPrelimit)
  let L := Prod.Lex (fun i j : b.ToType => i < j) (fun n m : ℕ => n < m)
  have hL : Ordinal.type L = ω*b := by
    change Ordinal.type (Prod.Lex (fun i j : b.ToType => i < j) (fun n m : ℕ => n < m)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_nat_lt, Ordinal.type_toType]
  obtain ⟨e⟩ := Ordinal.type_eq.mp (hL.trans (Ordinal.type_toType (ω*b)).symm)
  let P : SimpleGraph (b.ToType × ℕ) :=
    { Adj := fun x y => G.Adj (e x) (e y)
      symm := ⟨fun _ _ hadj => hadj.symm⟩
      loopless := ⟨fun x => G.loopless.irrefl (e x)⟩ }
  have localP (x) : (P.neighborSet x).Finite :=
    (hfin (e x)).preimage e.injective.injOn
  obtain ⟨S, hind, rich⟩ := simultaneous_all_columns P localP
  obtain ⟨grow, inside⟩ := lex_embedding_in_columns S rich
  let T : Set (ω*b).ToType := e '' S
  have trans : G.IsIndepSet T := by
    apply (isIndepSet_iff G).2
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact hind hx hy (fun h => ne (congrArg e h))
  have up : typeLT T ≤ ω*b := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
  have embed : L ↪r (fun x y : T => x < y) :=
    { toEmbedding :=
        { toFun := fun x => ⟨e (grow x), ⟨grow x, inside x, rfl⟩⟩
          inj' := fun _ _ eq => grow.injective (e.injective (congrArg Subtype.val eq)) }
      map_rel_iff' := by
        intro x y
        change e (grow x) < e (grow y) ↔ L x y
        exact e.map_rel_iff.trans grow.map_rel_iff }
  exact ⟨T,trans,le_antisymm up (by simpa only [hL] using embed.ordinal_type_le)⟩

end OrdinalRay

#print axioms OrdinalRay.full_order_type_of_locally_finite
