import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Nat.Nth

namespace OrdinalRay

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

end OrdinalRay

#print axioms OrdinalRay.lex_embedding_in_columns
