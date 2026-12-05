import Lean.Elab.Tactic.Omega

namespace Erdos132.RamifiedPacking

/-- A positive representative in the far half of a short interval cannot
reach another one, with either sign, before its tripled scale wraps. -/
theorem no_signed_hit (p s a b m : Nat) (a_le : a≤s) (b_le : b≤s)
    (b_pos : 0<b) (away : s<3*a) (scale : 3≤m) (nowrap : m*s+s<p) :
    (m*a)%p ≠ b%p ∧ (m*a)%p ≠ (p-b)%p := by
  have lo := Nat.mul_le_mul_right a scale
  have hi := Nat.mul_le_mul_left m a_le
  have ma : m*a<p := by omega
  have bp : b<p := by omega
  have neg : p-b<p := by omega
  rw [Nat.mod_eq_of_lt ma,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt neg]
  omega

/-- In a directed list of positions, consecutive selected vertices must
be at least L positions apart. -/
def spaced (L a : Nat) : List Nat → Prop
  | [] => True
  | b :: rest => a+L≤b ∧ spaced L b rest

theorem path_packing (L a b : Nat) (xs : List Nat) (start : a≤b)
    (gaps : spaced L a xs) (inside : ∀ x ∈ xs, x≤b) :
    a+L*xs.length≤b := by
  induction xs generalizing a with
  | nil => simpa using start
  | cons x rest ih =>
    have step := gaps.1
    have tail := ih x (inside x (by simp)) gaps.2
      (fun z hz => inside z (by simp [hz]))
    simp only [List.length_cons,Nat.mul_succ]
    omega

end Erdos132.RamifiedPacking

#print axioms Erdos132.RamifiedPacking.no_signed_hit
#print axioms Erdos132.RamifiedPacking.path_packing
