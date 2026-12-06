import Init
import Init.ByCases
import Init.Data.List.Perm
import Lean.Elab.Tactic.Omega

namespace Erdos41.PatternFiberUniqueness

/-- Equal-length sums of at most h supported natural numbers determine their lists up to permutation. -/
def BoundedUnique (h : Nat) (A : Nat → Prop) : Prop :=
  ∀ l r : List Nat, l.length ≤ h → l.length = r.length →
    (∀ x ∈ l, A x) → (∀ x ∈ r, A x) → l.sum = r.sum → l.Perm r

/-- All second coordinates carrying a specified first coordinate. -/
def fiber (a : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (i, j) :: xs => if i = a then j :: fiber a xs else fiber a xs

theorem count_fiber (a b : Nat) (xs : List (Nat × Nat)) :
    (fiber a xs).count b = xs.count (a, b) := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    rcases head with ⟨i, j⟩
    by_cases hi : i = a
    · subst i
      by_cases hj : j = b
      · subst j
        simp [fiber, List.count_cons, ih]
      · have hp : (a, j) ≠ (a, b) := fun e => hj (congrArg Prod.snd e)
        simp [fiber, List.count_cons, ih, hj, Ne.symm hj, hp, Ne.symm hp]
    · have hp : (i, j) ≠ (a, b) := fun e => hi (congrArg Prod.fst e)
      simp [fiber, List.count_cons, ih, hi, hp, Ne.symm hp]

theorem length_fiber (a : Nat) (xs : List (Nat × Nat)) :
    (fiber a xs).length = (xs.map Prod.fst).count a := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    rcases head with ⟨i, j⟩
    by_cases hi : i = a <;> simp_all [fiber, List.count_cons, eq_comm]

theorem length_fiber_le (a : Nat) (xs : List (Nat × Nat)) :
    (fiber a xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons head xs ih =>
    rcases head with ⟨i, j⟩
    by_cases hi : i = a
    · simpa [fiber, hi] using Nat.succ_le_succ ih
    · simpa [fiber, hi] using Nat.le_trans ih (Nat.le_succ _)

theorem mem_fiber (a b : Nat) (xs : List (Nat × Nat)) :
    b ∈ fiber a xs ↔ (a, b) ∈ xs := by
  induction xs with
  | nil => simp [fiber]
  | cons head xs ih =>
    rcases head with ⟨i, j⟩
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp_all [fiber, eq_comm]

theorem perm_of_fibers (l r : List (Nat × Nat))
    (hf : ∀ a, (fiber a l).Perm (fiber a r)) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro ab
  rcases ab with ⟨a, b⟩
  simpa only [count_fiber] using (hf a).count_eq b

/-- The injectivity step for a construction that stores a source sum and separate tag
sums for each source site. It works for any number of summands and any stencils. -/
theorem perm_of_source_and_fiber_sums
    {h : Nat} {A : Nat → Prop} {S : Nat → Nat → Prop}
    (source : BoundedUnique h A) (stencils : ∀ a, BoundedUnique h (S a))
    (l r : List (Nat × Nat))
    (hl : ∀ p ∈ l, A p.1 ∧ S p.1 p.2) (hr : ∀ p ∈ r, A p.1 ∧ S p.1 p.2)
    (lh : l.length ≤ h) (len : l.length = r.length)
    (sum₁ : (l.map Prod.fst).sum = (r.map Prod.fst).sum)
    (sum₂ : ∀ a, (fiber a l).sum = (fiber a r).sum) : l.Perm r := by
  have keys : (l.map Prod.fst).Perm (r.map Prod.fst) := by
    apply source
    · simpa using lh
    · simpa using len
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (hl p hp).1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact (hr p hp).1
    · exact sum₁
  apply perm_of_fibers
  intro a
  apply stencils a
  · exact Nat.le_trans (length_fiber_le a l) lh
  · simpa only [length_fiber] using keys.count_eq a
  · intro b hb
    exact (hl (a, b) ((mem_fiber a b l).mp hb)).2
  · intro b hb
    exact (hr (a, b) ((mem_fiber a b r).mp hb)).2
  · exact sum₂ a

#print axioms Erdos41.PatternFiberUniqueness.perm_of_source_and_fiber_sums

end Erdos41.PatternFiberUniqueness
