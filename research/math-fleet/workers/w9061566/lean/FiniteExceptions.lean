import BasisCount

namespace Erdos28.Basis

private def after : List Nat → Nat
  | [] => 0
  | x::xs => max (x+1) (after xs)

private theorem before_after (E : List Nat) (x : Nat) (hx : x ∈ E) : x < after E := by
  induction E with
  | nil => simp at hx
  | cons a E ih =>
    change x < max (a+1) (after E)
    rcases List.mem_cons.mp hx with h | h
    · exact Nat.lt_of_lt_of_le (by omega : x<a+1) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

/-- A finite list covering every exceptional sum supplies one cutoff for all
finite prefixes simultaneously. E may contain additional represented sums. -/
theorem fromFiniteExceptions (A : Nat → Prop) (E : List Nat)
    (basis : ∀ t, t ∉ E → ∃ x y, A x ∧ A y ∧ x+y=t) :
    ∃ lo, ∀ N, ∃ D : List Nat, D.Nodup ∧ (∀ x, x ∈ D ↔ x < N ∧ A x) ∧
      N-lo ≤ D.length^2 ∧ (2*lo≤N → N≤2*D.length^2) := by
  refine ⟨after E, fun N => prefix_lower A (after E) N ?_⟩
  intro t ht
  exact basis t (fun hm => Nat.not_lt_of_ge ht (before_after E _ hm))

#print axioms fromFiniteExceptions
end Erdos28.Basis
