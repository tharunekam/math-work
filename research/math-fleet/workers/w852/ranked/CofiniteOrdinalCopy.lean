import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Preimage

/-! A finite deletion leaves a full order copy of every limit ordinal. -/

namespace OrdinalRay

open Set Ordinal Order

/-- In a lexicographic sum of copies of ω, a common translation on all copies
avoids any finite list of forbidden vertices. -/
theorem avoid_finset_omega_blocks {I : Type} (r : I → I → Prop) (t : Finset (I × ℕ)) :
    ∃ e : Prod.Lex r (fun m n : ℕ => m < n) ↪r Prod.Lex r (fun m n : ℕ => m < n),
      ∀ p, e p ∉ t := by
  let cut := t.sup Prod.snd + 1
  let shift : (fun m n : ℕ => m < n) ↪r (fun m n : ℕ => m < n) :=
    RelEmbedding.ofMonotone (fun n => n + cut) (fun _ _ h => Nat.add_lt_add_right h cut)
  let e := (RelEmbedding.refl r).prodLexMap shift
  refine ⟨e, ?_⟩
  intro p hit
  have upper : (e p).2 ≤ t.sup Prod.snd := Finset.le_sup hit
  change p.2 + cut ≤ t.sup Prod.snd at upper
  exact (Nat.lt_succ_self (t.sup Prod.snd)).not_ge ((Nat.le_add_left cut p.2).trans upper)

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
