module
public import Init

@[expose] public section
namespace E19Twelve

/-- If deleting either of two different vertices removes every nonedge, the
only nonedge is the unordered pair of those very vertices. -/
theorem missing_pair_forces_both {V : Type} (meet : V → V → Prop)
    {a b u v : V} (different : a ≠ b) (edge : u ≠ v) (miss : ¬ meet u v)
    (withoutA : ∀ x y, x ≠ a → y ≠ a → x ≠ y → meet x y)
    (withoutB : ∀ x y, x ≠ b → y ≠ b → x ≠ y → meet x y) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  classical
  by_cases ua : u = a
  · have ub : u ≠ b := fun h => different (ua.symm.trans h)
    by_cases vb : v = b
    · exact Or.inl ⟨ua,vb⟩
    · exact False.elim (miss (withoutB u v ub vb edge))
  · by_cases va : v = a
    · have vb : v ≠ b := fun h => different (va.symm.trans h)
      by_cases ub : u = b
      · exact Or.inr ⟨ub,va⟩
      · exact False.elim (miss (withoutB u v ub vb edge))
    · exact False.elim (miss (withoutA u v ua va edge))

/-- Two genuinely different missing unordered pairs force uniqueness of a
one-vertex deletion that leaves a clique. -/
theorem two_misses_unique_omission {V : Type} (meet : V → V → Prop)
    {u v w z : V} (uv : u ≠ v) (wz : w ≠ z) (muv : ¬ meet u v) (mwz : ¬ meet w z)
    (separate : ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)))
    {a b : V} (withoutA : ∀ x y, x ≠ a → y ≠ a → x ≠ y → meet x y)
    (withoutB : ∀ x y, x ≠ b → y ≠ b → x ≠ y → meet x y) : a = b := by
  classical
  by_cases eq : a = b
  · exact eq
  · rcases missing_pair_forces_both meet eq uv muv withoutA withoutB with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      rcases missing_pair_forces_both meet eq wz mwz withoutA withoutB with ⟨h3,h4⟩ | ⟨h3,h4⟩
    · exact False.elim (separate (Or.inl ⟨h1.trans h3.symm,h2.trans h4.symm⟩))
    · exact False.elim (separate (Or.inr ⟨h1.trans h4.symm,h2.trans h3.symm⟩))
    · exact False.elim (separate (Or.inr ⟨h1.trans h4.symm,h2.trans h3.symm⟩))
    · exact False.elim (separate (Or.inl ⟨h1.trans h3.symm,h2.trans h4.symm⟩))

/-- A four- or five-line pencil in a seven-line system with incidence excess
at most twelve must miss at least two crossings. -/
theorem seven_pencil_two_misses (m excess missing : Nat) (lo : 4 ≤ m) (hi : m ≤ 5)
    (cap : excess ≤ 12) (cross : m + m*(7-m) ≤ excess+1+missing) : 2 ≤ missing := by
  have bounds : m=4 ∨ m=5 := by omega
  rcases bounds with rfl|rfl <;> omega

#print axioms missing_pair_forces_both
#print axioms two_misses_unique_omission
#print axioms seven_pencil_two_misses
end E19Twelve
