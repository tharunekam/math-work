prelude
import Init.Classical
import Init.Tactics

namespace Erdos132.OneMissingReduction

/-- If the missing color reduces to zero, the reductions distinguish every
realized positive color, including the missing one. -/
theorem colors_separated {C R : Type} (named realized : C → Prop)
    (reduce : C → R) (zero : R)
    (nonzero : ∀ c, named c → reduce c ≠ zero)
    (separate : ∀ c d, named c → named d → reduce c = reduce d → c = d)
    (oneMissing : ∀ c d, realized c → realized d → ¬ named c → ¬ named d → c = d)
    {h : C} (rh : realized h) (zh : reduce h = zero) :
    ∀ c d, realized c → realized d → reduce c = reduce d → c = d := by
  have nh : ¬ named h := fun hh => nonzero h hh zh
  intro c d rc rd e
  cases Classical.em (named c) with
  | inl nc =>
    cases Classical.em (named d) with
    | inl nd => exact separate c d nc nd e
    | inr nd =>
      have same := oneMissing d h rd rh nd nh
      exact False.elim (nonzero c nc (e.trans ((congrArg reduce same).trans zh)))
  | inr nc =>
    cases Classical.em (named d) with
    | inl nd =>
      have same := oneMissing c h rc rh nc nh
      exact False.elim (nonzero d nd (e.symm.trans ((congrArg reduce same).trans zh)))
    | inr nd => exact oneMissing c d rc rd nc nd

/-- Locations cannot coalesce when all but one positive edge color have
distinct, nonzero residues and a common set of unaffected probes separates
the original sites. The probes skip either endpoint, so diagonal zero never
has to be distinguished from the missing positive color. -/
theorem sites_separated {P C R V I : Type} (dist : P → P → C)
    (loc : P → V) (reduce : C → R) (zero : R) (pin : I → P)
    (named realized : C → Prop)
    (positive : ∀ x y, x ≠ y → realized (dist x y))
    (nonzero : ∀ c, named c → reduce c ≠ zero)
    (distinct : ∀ c d, named c → named d → reduce c = reduce d → c = d)
    (oneMissing : ∀ c d, realized c → realized d → ¬ named c → ¬ named d → c = d)
    (zeroOnCollision : ∀ x y, loc x = loc y → reduce (dist x y) = zero)
    (sameSpokes : ∀ x y, loc x = loc y → ∀ i, reduce (dist x (pin i)) = reduce (dist y (pin i)))
    (determined : ∀ x y, (∀ i, x ≠ pin i → y ≠ pin i → dist x (pin i) = dist y (pin i)) → x = y) :
    ∀ x y, loc x = loc y → x = y := by
  intro x y e
  cases Classical.em (x = y) with
  | inl same => exact same
  | inr different =>
    have z := zeroOnCollision x y e
    have sep := colors_separated named realized reduce zero nonzero distinct oneMissing
      (positive x y different) z
    apply determined x y
    intro i hx hy
    exact sep _ _ (positive _ _ hx) (positive _ _ hy) (sameSpokes x y e i)

#print axioms colors_separated
#print axioms sites_separated
end Erdos132.OneMissingReduction
