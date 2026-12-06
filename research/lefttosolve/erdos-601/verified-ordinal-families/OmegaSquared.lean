import PlaneLimit
import Mathlib.Data.Nat.Nth
import FormalConjectures.ErdosProblems.«601»

/-! The registered graph partition property at omega squared. -/

namespace OrdinalRay

open Ordinal SimpleGraph

private abbrev PlaneOrder := Prod.Lex (fun i j : ℕ => i < j) (fun a b : ℕ => a < b)

/-- Infinite columns in infinitely many positions contain a full lexicographic
copy of the plane. Both coordinate enumerations preserve their natural orders. -/
theorem embed_in_positive_plane (S : Set (ℕ × ℕ)) (large : (liveColumns S).Infinite) :
    ∃ f : PlaneOrder ↪r PlaneOrder, ∀ x, f x ∈ S := by
  classical
  let col := Nat.nth (fun i : ℕ => i ∈ liveColumns S)
  have colmono : StrictMono col := Nat.nth_strictMono large
  have live (i : ℕ) : col i ∈ liveColumns S := Nat.nth_mem_of_infinite large i
  let row (i : ℕ) := Nat.nth (fun n : ℕ => (col i,n) ∈ S)
  have rowmono (i : ℕ) : StrictMono (row i) := Nat.nth_strictMono (live i)
  let pick (x : ℕ × ℕ) : ℕ × ℕ := (col x.1,row x.1 x.2)
  have inj : Function.Injective pick := by
    rintro ⟨i,m⟩ ⟨j,n⟩ eq
    have ij : i = j := colmono.injective (congrArg Prod.fst eq)
    subst j
    exact Prod.ext rfl ((rowmono i).injective (congrArg Prod.snd eq))
  let e : PlaneOrder ↪r PlaneOrder :=
    { toEmbedding := ⟨pick,inj⟩
      map_rel_iff' := by
        rintro ⟨i,m⟩ ⟨j,n⟩
        simp only [PlaneOrder, Prod.lex_def]
        change (col i < col j ∨ col i = col j ∧ row i m < row j n) ↔
          (i < j ∨ i = j ∧ m < n)
        constructor
        · rintro (lt | ⟨eq,h⟩)
          · exact Or.inl (colmono.lt_iff_lt.mp lt)
          · obtain rfl := colmono.injective eq
            exact Or.inr ⟨rfl,(rowmono i).lt_iff_lt.mp h⟩
        · rintro (lt | ⟨rfl,h⟩)
          · exact Or.inl (colmono lt)
          · exact Or.inr ⟨rfl,rowmono i h⟩ }
  exact ⟨e,fun x => Nat.nth_mem_of_infinite (live x.1) x.2⟩

/-- The registered path-or-full-independent-set property at omega squared, for
arbitrary graphs without local degree assumptions. -/
theorem at_omega_squared : Erdos601.HasPathOrIndepSetOfType.{0} (ω * ω) := by
  classical
  intro G
  have hL : Ordinal.type PlaneOrder = ω * ω := by
    simp only [PlaneOrder, Ordinal.type_prod_lex, Ordinal.type_nat_lt]
  obtain ⟨e⟩ := Ordinal.type_eq.mp (hL.trans (Ordinal.type_toType (ω*ω)).symm)
  let P : SimpleGraph (ℕ × ℕ) := G.comap e
  by_cases ray : HasRay P
  · obtain ⟨f,inj,adj⟩ := ray
    exact Or.inl ⟨fun n => e (f n), e.injective.comp inj, adj⟩
  obtain ⟨S, independent, large⟩ := independent_in_infinitely_many_columns P ray
  obtain ⟨grow, inside⟩ := embed_in_positive_plane S large
  let T : Set (ω*ω).ToType := e '' S
  have translated : G.IsIndepSet T := by
    apply (isIndepSet_iff G).2
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact independent hx hy (fun h => ne (congrArg e h))
  have bounded : typeLT T ≤ ω*ω := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
  let intoT : PlaneOrder ↪r (fun x y : T => x < y) :=
    { toEmbedding :=
        { toFun := fun x => ⟨e (grow x), ⟨grow x, inside x, rfl⟩⟩
          inj' := fun _ _ h => grow.injective (e.injective (congrArg Subtype.val h)) }
      map_rel_iff' := by
        intro x y
        change e (grow x) < e (grow y) ↔ PlaneOrder x y
        exact e.map_rel_iff.trans grow.map_rel_iff }
  exact Or.inr ⟨T, translated, le_antisymm bounded (by
    simpa only [hL] using intoT.ordinal_type_le)⟩

end OrdinalRay

#print axioms OrdinalRay.embed_in_positive_plane
#print axioms OrdinalRay.at_omega_squared
