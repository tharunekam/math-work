import SingularMappingDiagonal
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-! Cardinal hypotheses for the diagonal row selection in Hajnal's free-set theorem. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- Every family smaller than the cofinality of a linear order has a strict upper bound. -/
theorem strict_bound_of_small_domain {A Z : Type} [LinearOrder Z]
    (small : #A < Order.cof Z) (f : A → Z) : ∃ z, ∀ a, f a < z := by
  by_contra! none
  have cofinal : IsCofinal (Set.range f) := by
    intro z
    obtain ⟨a, ha⟩ := none z
    exact ⟨f a, ⟨a, rfl⟩, ha⟩
  exact small.not_ge ((Order.cof_le cofinal).trans Cardinal.mk_range_le)

/-- Choose a full color class, then divide it into as many full subrows as there
are colors. Both operations preserve the cardinality of the original row. -/
theorem full_monochromatic_columns {X Z : Type} (inf : ℵ₀ ≤ #X)
    (small : #Z < (#X).ord.cof) (rank : X → Z) :
    ∃ C : HajnalColumns Z X, ∀ z x, rank (C.put z x) = C.cutoff := by
  obtain ⟨c, size⟩ := Cardinal.infinite_pigeonhole rank inf small
  let A := rank ⁻¹' {c}
  have fit : #(Z × X) ≤ #A := by
    change #(Z × X) ≤ #(rank ⁻¹' {c})
    rw [size, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le inf (small.le.trans (Cardinal.cof_ord_le _)) le_rfl
  obtain ⟨e⟩ := (Cardinal.le_def (Z × X) A).mp fit
  let C : HajnalColumns Z X :=
    { cutoff := c
      put := fun z x => (e (z,x)).val
      inj := by
        intro a b x y h
        have eq := e.injective (Subtype.ext h)
        exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩ }
  exact ⟨C, fun z x => (e (z,x)).property⟩

/-- If the number of rows and countably many hits fit below the cofinality
of the cutoff order, and the cardinal of that order fits below each row's
cofinality, a simultaneous full subrow survives all directed edges. -/
theorem cardinal_diagonal_free_rows {I Z : Type} {R : I → Type}
    [LinearOrder I] [WellFoundedLT I] [LinearOrder Z] [Nonempty Z]
    (few_rows : #I < Order.cof Z) (few_hits : ℵ₀ < Order.cof Z)
    (inf : ∀ i, ℵ₀ ≤ #(R i)) (wide : ∀ i, #Z < (#(R i)).ord.cof)
    (out : ∀ i, R i → ℕ → Option (Sigma R))
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out i x n ≠ some ⟨i,y⟩)
    (forward : ∀ i j, i < j → ∀ (x : R i) (y : R j) n, out i x n ≠ some ⟨j,y⟩) :
    ∃ retain : ∀ i, R i → R i,
      (∀ i x y, retain i x = retain i y → x = y) ∧
      ∀ i j (x : R i) (y : R j), (⟨i,x⟩ : Sigma R) ≠ ⟨j,y⟩ →
        ∀ n, out i (retain i x) n ≠ some ⟨j, retain j y⟩ := by
  exact diagonal_free_rows (fun i j : I => i < j) wellFounded_lt lt_trichotomy
    (fun a b : Z => a < b) (fun _ _ => lt_asymm) (Classical.choice inferInstance)
    (strict_bound_of_small_domain (by simpa using few_hits))
    (strict_bound_of_small_domain few_rows)
    (fun i => full_monochromatic_columns (inf i) (wide i)) out within forward

end OrdinalRay

#print axioms OrdinalRay.strict_bound_of_small_domain
#print axioms OrdinalRay.full_monochromatic_columns
#print axioms OrdinalRay.cardinal_diagonal_free_rows
