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
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals
    first
    | exact hF a ha b hb c hc d hd he
    | exact hT a ha b hb c hc d hd he
    | first | obtain ⟨ar, asmall⟩ := old a ha | have ar := residue a ha
      first | obtain ⟨br, bsmall⟩ := old b hb | have br := residue b hb
      first | obtain ⟨cr, csmall⟩ := old c hc | have cr := residue c hc
      first | obtain ⟨dr, dsmall⟩ := old d hd | have dr := residue d hd
      omega

end W96ResidueGluing
