import Mathlib

namespace Erdos552.TriangleMultipliers

/-- Equality of ordered differences either comes from the zero difference or
    identifies the two first points. -/
theorem first_eq_or_first_eq {V : Type*} [AddGroup V] (D : Set V)
    (hs : ∀ a b c d : V, a ∈ D → b ∈ D → c ∈ D → d ∈ D →
      a ≠ b → c ≠ d → a-b = c-d → a=c ∧ b=d)
    (a b c d : V) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (he : a-b = c-d) : a=b ∨ a=c := by
  by_cases h : a=b
  · exact Or.inl h
  · have hcd : c ≠ d := by
      intro hh
      apply h
      apply sub_eq_zero.mp
      simpa [hh] using he
    exact Or.inr (hs a b c d ha hb hc hd h hcd he).1

/-- The scalar relation producing the triangle-symmetry collision. -/
theorem triangle_relation {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (t u : K) (x y : V) (h : 1+t+u=0) :
    x - t • y = u • y - (-x-y) := by
  have hc : u+1 = -t := by linear_combination h
  calc
    x - t • y = x + (-t) • y := by rw [neg_smul, sub_eq_add_neg]
    _ = x + (u+1) • y := by rw [hc]
    _ = u • y - (-x-y) := by rw [add_smul, one_smul]; abel

/-- A difference-unique set invariant under the triangle rotation and two
    multiplier scalars is supported on the corresponding eigenspaces. -/
theorem forced_eigen {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : Set V) (T : V → V) (t u : K)
    (hs : ∀ a b c d : V, a ∈ D → b ∈ D → c ∈ D → d ∈ D →
      a ≠ b → c ≠ d → a-b = c-d → a=c ∧ b=d)
    (hT : ∀ x ∈ D, T x ∈ D) (ht : ∀ x ∈ D, t • x ∈ D)
    (hu : ∀ x ∈ D, u • x ∈ D)
    (hTsum : ∀ x : V, T (T x) = -x-T x) (h : 1+t+u=0)
    (x : V) (hx : x ∈ D) : x = t • T x ∨ x = u • T x := by
  have hTx := hT x hx
  have he : x - t • T x = u • T x - T (T x) := by
    rw [hTsum x]
    exact triangle_relation t u x (T x) h
  exact first_eq_or_first_eq D hs x (t • T x) (u • T x) (T (T x))
    hx (ht _ hTx) (hu _ hTx) (hT _ hTx) he

/-- The two equally sized eigenspaces give the numerical bound q <= 7. -/
theorem two_eigenspace_bound (q n : ℕ) (hq : q = 2*n+1)
    (h : n*(n-1) ≤ q-1) : q ≤ 7 := by
  by_contra! hh
  have hn : 4 ≤ n := by omega
  have hn' : 3 ≤ n-1 := by omega
  have hm := Nat.mul_le_mul_left n hn'
  omega

end Erdos552.TriangleMultipliers

#print axioms Erdos552.TriangleMultipliers.first_eq_or_first_eq
#print axioms Erdos552.TriangleMultipliers.triangle_relation
#print axioms Erdos552.TriangleMultipliers.forced_eigen
#print axioms Erdos552.TriangleMultipliers.two_eigenspace_bound
