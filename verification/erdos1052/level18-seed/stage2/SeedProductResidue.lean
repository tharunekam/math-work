import Init

namespace SeedProductResidue

/-- A product of numbers in the two residue classes 1 and -1 stays in those classes. -/
theorem signs (xs : List Nat) (h : ∀ x ∈ xs, x % 53 = 1 ∨ x % 53 = 52) :
    xs.prod % 53 = 1 ∨ xs.prod % 53 = 52 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.prod_cons]
    rw [Nat.mul_mod]
    rcases h x (List.mem_cons_self ..) with a | a <;>
      rcases tail with b | b <;> rw [a,b] <;> decide

/-- For every positive m the odd part (53^m+1)/2 has residue 27 modulo 53. -/
theorem residue {m f : Nat} (hm : 0 < m) (form : 53^m+1 = 2*f) :
    f % 53 = 27 := by
  have zero : 53^m % 53 = 0 := by
    cases m with
    | zero => omega
    | succ m => simp [Nat.pow_succ]
  omega

/-- One factor is outside both sign classes, in every factorization. -/
theorem off_signs {xs : List Nat} {m : Nat} (hm : 0 < m)
    (form : 53^m+1 = 2*xs.prod) : ∃ p ∈ xs, p % 53 ≠ 1 ∧ p % 53 ≠ 52 := by
  have value := residue hm form
  apply Classical.byContradiction
  intro no
  have allsigns : ∀ x ∈ xs, x % 53 = 1 ∨ x % 53 = 52 := by
    intro x hx
    by_cases one : x % 53 = 1
    · exact Or.inl one
    · by_cases neg : x % 53 = 52
      · exact Or.inr neg
      · exact False.elim (no ⟨x, hx, one, neg⟩)
  rcases signs xs allsigns with h | h <;> omega

/-- In a factor table with q+1=2*c*53^s, an off-sign factor has s=0. -/
theorem zero_row {rows : List (Nat × Nat)} {m : Nat} (hm : 0 < m)
    (form : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (rowsForm : ∀ v ∈ rows, ∃ c : Nat, v.1+1=2*c*53^v.2) :
    ∃ p, (p,0) ∈ rows ∧ p % 53 ≠ 1 ∧ p % 53 ≠ 52 := by
  obtain ⟨p, hp, pos, neg⟩ := off_signs hm form
  obtain ⟨⟨q,s⟩, mem, rfl⟩ := List.mem_map.mp hp
  obtain ⟨c, eqn⟩ := rowsForm _ mem
  cases s with
  | zero => exact ⟨q, mem, pos, neg⟩
  | succ s =>
    change q+1=2*c*53^(s+1) at eqn
    rw [Nat.pow_succ, ← Nat.mul_assoc] at eqn
    change q % 53 ≠ 52 at neg
    omega

end SeedProductResidue
