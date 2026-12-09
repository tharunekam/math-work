module
prelude

public import A239207ThinFinite
public import Init.NotationExtra

public section

namespace OMA.S_oeis_a239207
end OMA.S_oeis_a239207

namespace OMA.R_oeis_a239207_R1
local notation "ℕ" => Nat
open OMA.S_oeis_a239207

/-- The original registered H2 declaration reproduced verbatim. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (k * pt n * q n * r n - 1).Prime

end OMA.R_oeis_a239207_R1

namespace A239207Tail.Join
open OMA.S_oeis_a239207

theorem original_H2_formula_iff_after_1016 :
    OMA.R_oeis_a239207_R1.H2 ↔
      ∀ n : Nat, 1016 < n → ∃ k : Nat, 0 < k ∧ k ≤ n ∧ (k * pt n * q n * r n - 1).Prime :=
  actual_expanded_H2_iff

end A239207Tail.Join

#print axioms A239207Tail.Join.original_H2_formula_iff_after_1016
