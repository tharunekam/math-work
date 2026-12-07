import SmallNaturalStrata
import Mathlib.Order.WellFoundedSet

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

universe u

/-- The lexicographic sum over the natural numbers of any family of
well-orders is well-ordered. -/
theorem nat_sigma_lex_well_order {X : ℕ → Type u} (r : ∀ n, X n → X n → Prop)
    [∀ n, IsWellOrder (X n) (r n)] :
    IsWellOrder (Σ n, X n) (Sigma.Lex (· < ·) r) := by
  have all : ∀ n, ∀ x : X n, Acc (Sigma.Lex (· < ·) r) ⟨n, x⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n earlier =>
      intro x
      induction x using (inferInstance : IsWellOrder (X n) (r n)).wf.induction with
      | _ x inside =>
        constructor
        rintro ⟨m, y⟩ edge
        cases edge with
        | left _ _ lower => exact earlier m lower y
        | right _ _ lower => exact inside y lower
  exact { wf := ⟨fun x => all x.1 x.2⟩ }

/-- The cardinality of the n-th stratum of a dependent sum is precisely the
cardinality of its n-th fiber, including empty fibers. -/
theorem cardinal_nat_sigma_fiber (X : ℕ → Type u) (n : ℕ) :
    #({x : (Σ i, X i) | x.1 = n} : Set _) = #(X n) := by
  let put : X n → (Σ i, X i) := Sigma.mk n
  have inj : Function.Injective put := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have image : Set.range put = {x | x.1 = n} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      rfl
    · rcases x with ⟨i,y⟩
      intro eq
      change i = n at eq
      subst i
      exact ⟨y,rfl⟩
  rw [← image, Cardinal.mk_range_eq _ inj]

/-- The concrete lexicographic sum has initial order type whenever its block
cardinalities lie strictly below κ and are cofinal in κ. -/
theorem nat_lex_sum_type_of_cofinal_cardinals {X : ℕ → Type u} (r : ∀ n, X n → X n → Prop)
    [∀ n, IsWellOrder (X n) (r n)] (κ : Cardinal.{u}) (inf : ℵ₀ ≤ κ)
    (below : ∀ n, #(X n) < κ) (cofinal : ∀ c < κ, ∃ n, c < #(X n)) :
    @Ordinal.type (Σ n, X n) (Sigma.Lex (· < ·) r) (nat_sigma_lex_well_order r) = κ.ord := by
  let : IsWellOrder (Σ n, X n) (Sigma.Lex (· < ·) r) := nat_sigma_lex_well_order r
  have size : κ ≤ #(Σ n, X n) := by
    apply le_of_not_gt
    intro less
    obtain ⟨n, larger⟩ := cofinal _ less
    have inj : Function.Injective (Sigma.mk n : X n → (Σ i, X i)) :=
      fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact larger.not_ge (Cardinal.mk_le_of_injective inj)
  apply type_eq_initial_of_natural_strata _ κ inf size Sigma.fst
  · intro x y edge
    rcases Sigma.lex_iff.mp edge with lt | ⟨eq, _⟩
    · exact lt.le
    · exact eq.le
  · intro n
    rw [cardinal_nat_sigma_fiber]
    exact below n

end OrdinalRay

#print axioms OrdinalRay.nat_sigma_lex_well_order
#print axioms OrdinalRay.cardinal_nat_sigma_fiber
#print axioms OrdinalRay.nat_lex_sum_type_of_cofinal_cardinals
