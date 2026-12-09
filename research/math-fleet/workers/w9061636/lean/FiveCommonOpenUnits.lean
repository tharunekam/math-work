import Mathlib

open scoped BigOperators

namespace BealCM.FiveFibre.CommonOpen

section Units

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- Inverting the ordinate makes every finite branch factor invertible. -/
theorem branch_factors_unit (X Y : R) (r : ι → R)
    (hcurve : Y ^ 2 = ∏ j : ι, (X - r j)) (hY : IsUnit Y) :
    ∀ j, IsUnit (X - r j) := by
  apply IsUnit.prod_univ_iff.mp
  rw [← hcurve]
  exact hY.pow 2

/-- The wild coordinate denominator is invertible on the common open
because its pole is one of the removed branch points. -/
theorem wild_pole_unit (X Y L d : R) (r : ι → R) (j : ι)
    (hcurve : Y ^ 2 = ∏ k : ι, (X - r k)) (hY : IsUnit Y)
    (hd : IsUnit d) (hpole : d * r j = L) :
    IsUnit (L - d * X) := by
  have root := branch_factors_unit X Y r hcurve hY j
  have factor : L - d * X = -d * (X - r j) := by
    rw [← hpole]
    ring
  rw [factor]
  exact hd.neg.mul root

end Units

section Restriction

variable {F : Type*} [CommRing F]

/-- Forward stability under a finite-order ring automorphism already
implies inverse stability. -/
theorem inverse_mem (S : Subring F) (σ : F ≃+* F)
    (hf : ∀ x ∈ S, σ x ∈ S) (n : ℕ) (hn : 0 < n)
    (hp : ∀ x, (σ^[n]) x = x) {x : F} (hx : x ∈ S) :
    σ.symm x ∈ S := by
  have iter (k : ℕ) : (σ^[k]) x ∈ S := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hf _ ih
  have he := hp (σ.symm x)
  have hs : n = (n - 1) + 1 := by omega
  rw [hs, Function.iterate_succ_apply, RingEquiv.apply_symm_apply] at he
  rw [← he]
  exact iter (n - 1)

/-- A finite-order function-field action preserving the explicit common
open chart restricts to an actual ring automorphism of that chart. -/
def restrictAction (S : Subring F) (σ : F ≃+* F)
    (hf : ∀ x ∈ S, σ x ∈ S) (n : ℕ) (hn : 0 < n)
    (hp : ∀ x, (σ^[n]) x = x) : S ≃+* S where
  toFun x := ⟨σ x, hf x x.property⟩
  invFun x := ⟨σ.symm x, inverse_mem S σ hf n hn hp x.property⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul σ (x : F) (y : F))
  map_add' x y := Subtype.ext (map_add σ (x : F) (y : F))

theorem restrictAction_apply (S : Subring F) (σ : F ≃+* F)
    (hf : ∀ x ∈ S, σ x ∈ S) (n : ℕ) (hn : 0 < n)
    (hp : ∀ x, (σ^[n]) x = x) (x : S) :
    ((restrictAction S σ hf n hn hp x : S) : F) = σ x := rfl

end Restriction

#print axioms branch_factors_unit
#print axioms wild_pole_unit
#print axioms inverse_mem
#print axioms restrictAction_apply
end BealCM.FiveFibre.CommonOpen
