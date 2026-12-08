import Mathlib

namespace W163.SingleCircuit

/-- Expand the polar form after inserting the two basis components of the extra point. -/
theorem rawExpansion (si sj pA pB AB : Bool) :
    ((pA ^^ pB) ^^ (((sj && pB) ^^ (si && pA)) ^^ AB)) =
      (((!si && pA) ^^ (!sj && pB)) ^^ AB) := by
  cases si <;> cases sj <;> cases pA <;> cases pB <;> cases AB <;> decide

/-- Modulo the anchored basis-triangle relation, the diagonal terms reverse
the two support tests in the expansion. -/
theorem diagonalReduction (si sj u v w t : Bool)
    (h : ((u ^^ v) ^^ w) = false) :
    (((!si && u) ^^ (!sj && v)) ^^ (w ^^ t)) =
      (((si && u) ^^ (sj && v)) ^^ t) := by
  cases si <;> cases sj <;> cases u <;> cases v <;> cases w <;> cases t <;>
    simp_all

/-- Three generators of a two-dimensional shared-index quotient have only
the all-ones dependence. -/
theorem tripleCoefficient (a b c : Bool)
    (h1 : (a ^^ c) = false) (h2 : (b ^^ c) = false) :
    a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Four occurrences of any matching coordinate cancel. -/
theorem matchingCancellation (a : Bool) :
    ((a ^^ a) ^^ (a ^^ a)) = false := by
  cases a <;> decide

/-- Triangle equality propagates to every edge through a fixed anchor. -/
theorem edgeConstant {α : Type*} (root : α) (f : α → α → Bool)
    (c : Bool)
    (hs : ∀ x y, f x y = f y x)
    (hr : ∀ x, x ≠ root → f root x = c)
    (ht : ∀ x y, x ≠ y → x ≠ root → y ≠ root → f x y = f root x) :
    ∀ x y, x ≠ y → f x y = c := by
  intro x y hxy
  by_cases hx : x = root
  · subst x
    exact hr y (Ne.symm hxy)
  · by_cases hy : y = root
    · subst y
      exact (hs x root).trans (hr x hx)
    · exact (ht x y hxy hx hy).trans (hr x hx)

#print axioms rawExpansion
#print axioms diagonalReduction
#print axioms tripleCoefficient
#print axioms matchingCancellation
#print axioms edgeConstant

end W163.SingleCircuit
