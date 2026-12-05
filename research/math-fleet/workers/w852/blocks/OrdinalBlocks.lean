import LocallyFiniteColumns
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Nat.Nth
import FormalConjectures.ErdosProblems.«601»

namespace OrdinalRay

open Ordinal SimpleGraph

/-- Thinning each natural-number column infinitely often gives a full lexicographic
order embedding whose entire range lies in the chosen set. -/
theorem lex_embedding_in_columns {J : Type} [LinearOrder J]
    (S : Set (J × ℕ)) (rich : ∀ i : J, {n : ℕ | (i,n) ∈ S}.Infinite) :
    ∃ f : (Prod.Lex (fun i j : J => i < j) (fun n m : ℕ => n < m)) ↪r
          (Prod.Lex (fun i j : J => i < j) (fun n m : ℕ => n < m)),
      ∀ x, f x ∈ S := by
  classical
  let nth (i : J) := Nat.nth (fun n : ℕ => (i,n) ∈ S)
  have mono (i : J) : StrictMono (nth i) := Nat.nth_strictMono (rich i)
  let F (x : J × ℕ) : J × ℕ := (x.1,nth x.1 x.2)
  have inj : Function.Injective F := by
    rintro ⟨i,n⟩ ⟨j,m⟩ e
    have ij : i = j := congrArg Prod.fst e
    subst j
    have nm : n = m := (mono i).injective (congrArg Prod.snd e)
    exact congrArg (fun t : ℕ => (i,t)) nm
  let emb : Prod.Lex (fun i j : J => i < j) (fun n m : ℕ => n < m) ↪r
      Prod.Lex (fun i j : J => i < j) (fun n m : ℕ => n < m) :=
    { toEmbedding := ⟨F,inj⟩
      map_rel_iff' := by
        rintro ⟨i,n⟩ ⟨j,m⟩
        simp only [Prod.lex_def]
        change (i < j ∨ i = j ∧ nth i n < nth j m) ↔ (i < j ∨ i = j ∧ n < m)
        by_cases eq : i = j
        · subst j
          simp [(mono i).lt_iff_lt]
        · simp [eq] }
  exact ⟨emb, fun x => Nat.nth_mem_of_infinite (rich x.1) x.2⟩

/-- For every limit ordinal, a graph with finite vertex degrees contains an
independent set of the full order type; this includes the independence frontier. -/
theorem full_order_type_of_locally_finite (a : Ordinal.{0}) (ha : Order.IsSuccLimit a)
    (G : SimpleGraph a.ToType) (hfin : ∀ x, (G.neighborSet x).Finite) :
    ∃ S : Set a.ToType, G.IsIndepSet S ∧ typeLT S = a := by
  classical
  obtain ⟨b, rfl⟩ := (Ordinal.isSuccLimit_iff_omega0_dvd.mp ha).2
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
  exact ⟨T,trans,le_antisymm up (hL ▸ embed.ordinal_type_le)⟩

end OrdinalRay

#print axioms OrdinalRay.lex_embedding_in_columns
#print axioms OrdinalRay.full_order_type_of_locally_finite
