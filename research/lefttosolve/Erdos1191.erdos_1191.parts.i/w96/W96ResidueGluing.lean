import FormalConjecturesUtil

/-! Residue conditions for adjoining marks to a Sidon prefix. -/

namespace W96ResidueGluing

/-- A finite prefix supported in `[0,S]` can be joined to a Sidon set in
one residue class. The two strict inequalities separate the residues of the
three possible kinds of unordered pair sums, including doubles. -/
theorem sidon_union_residue {F T : Set ℕ} {S R M : ℕ}
    (hF : IsSidon F) (hT : IsSidon T)
    (bounded : ∀ x ∈ F, x ≤ S) (residue : ∀ x ∈ T, x % M = R)
    (space : 2 * S < R) (period : 2 * R < M) : IsSidon (F ∪ T) := by
  have old (x : ℕ) (hx : x ∈ F) : x % M = x ∧ x ≤ S := by
    have h := bounded x hx
    exact ⟨Nat.mod_eq_of_lt (by omega), h⟩
  have small (x : ℕ) (hx : x ∈ F ∪ T) : x % M ≤ R := by
    rcases hx with h | h
    · obtain ⟨e, upper⟩ := old x h
      omega
    · exact le_of_eq (residue x h)
  have reduce (x y : ℕ) (hx : x ∈ F ∪ T) (hy : y ∈ F ∪ T) :
      (x + y) % M = x % M + y % M := by
    have h₁ := small x hx
    have h₂ := small y hy
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show x % M + y % M < M by omega)]
  intro a ha b hb c hc d hd he
  have eqRes := congrArg (fun n : ℕ => n % M) he
  change (a + c) % M = (b + d) % M at eqRes
  rw [reduce a c ha hc, reduce b d hb hd] at eqRes
  have classify (x : ℕ) (hx : x ∈ F ∪ T) :
      (x ∈ F ∧ x % M = x ∧ x ≤ S) ∨ (x ∈ T ∧ x % M = R) := by
    rcases hx with h | h
    · exact Or.inl ⟨h, old x h⟩
    · exact Or.inr ⟨h, residue x h⟩
  rcases classify a ha with ⟨haF, ar, asmall⟩ | ⟨haT, ar⟩ <;>
    rcases classify b hb with ⟨hbF, br, bsmall⟩ | ⟨hbT, br⟩ <;>
    rcases classify c hc with ⟨hcF, cr, csmall⟩ | ⟨hcT, cr⟩ <;>
    rcases classify d hd with ⟨hdF, dr, dsmall⟩ | ⟨hdT, dr⟩
  all_goals first
    | exact hF a haF b hbF c hcF d hdF he
    | exact hT a haT b hbT c hcT d hdT he
    | omega

end W96ResidueGluing
