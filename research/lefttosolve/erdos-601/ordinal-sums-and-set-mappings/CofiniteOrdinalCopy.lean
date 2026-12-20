import FiniteBlockTranslation
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Finset.Preimage

/-! A finite deletion leaves a full order copy of every limit ordinal. -/

namespace OrdinalRay

open Set Ordinal Order

/-- In a lexicographic sum of copies of ω, a common translation on all copies
avoids any finite list of forbidden vertices. -/
theorem avoid_finset_omega_blocks {I : Type} (r : I → I → Prop) (t : Finset (I × ℕ)) :
    ∃ e : Prod.Lex r (fun m n : ℕ => m < n) ↪r Prod.Lex r (fun m n : ℕ => m < n),
      ∀ p, e p ∉ t := by
  classical
  obtain ⟨f, inj, rel, outside⟩ := translate_away_finite_blocks r t.toList
  let e : Prod.Lex r (fun m n : ℕ => m < n) ↪r Prod.Lex r (fun m n : ℕ => m < n) :=
    { toEmbedding := ⟨f, fun {_ _} h => inj _ _ h⟩
      map_rel_iff' := by
        intro a b
        change Prod.Lex r (fun m n : ℕ => m < n) (f a) (f b) ↔ Prod.Lex r (fun m n : ℕ => m < n) a b
        simpa only [Prod.lex_def] using rel a b }
  exact ⟨e, fun p hit => outside p (Finset.mem_toList.mpr hit)⟩

/-- Every limit ordinal contains an order copy of itself outside any given finite subset. -/
theorem avoid_finset_at_limit (α : Ordinal.{0}) (limit : IsSuccLimit α)
    (t : Finset α.ToType) :
    ∃ e : (fun a b : α.ToType => a < b) ↪r (fun a b : α.ToType => a < b), ∀ a, e a ∉ t := by
  classical
  obtain ⟨β, hβ⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp limit.isSuccPrelimit
  let r := Prod.Lex (fun i j : β.ToType => i < j) (fun m n : ℕ => m < n)
  have value : Ordinal.type r = α := by
    change Ordinal.type (Prod.Lex (fun i j : β.ToType => i < j) (fun m n : ℕ => m < n)) = α
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_nat_lt, hβ]
  let q := (Ordinal.type_eq.mp (value.trans (Ordinal.type_toType α).symm)).some
  let bad := t.preimage q q.injective.injOn
  obtain ⟨e, avoids⟩ := avoid_finset_omega_blocks (fun i j : β.ToType => i < j) bad
  let f := q.symm.toRelEmbedding.trans (e.trans q.toRelEmbedding)
  refine ⟨f, ?_⟩
  intro a hit
  apply avoids (q.symm a)
  exact Finset.mem_preimage.mpr hit

end OrdinalRay

#print axioms OrdinalRay.avoid_finset_omega_blocks
#print axioms OrdinalRay.avoid_finset_at_limit
