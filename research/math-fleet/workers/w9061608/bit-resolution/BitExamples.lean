import Masks

namespace W9061608.GraphResolution.Masks.Examples

private def clauses : Nat → Mask
  | 0 => ⟨2^1 ||| 2^2,0⟩
  | 1 => ⟨0,2^1⟩
  | 2 => ⟨0,2^2⟩
  | _ => ⟨0,0⟩

private def steps : Nat → List Step
  | 3 => [.negative 1 1,.positive 0 2,.clash 2]
  | _ => []

theorem explicit_both_signs (σ : Nat → Bool)
    (one : HoldsSome σ (clauses 0)) (two : HoldsSome σ (clauses 1))
    (three : HoldsSome σ (clauses 2)) : False := by
  apply refutation clauses steps 3 3 (by decide) _ σ
  · intro i lo hi
    have eq : i = 3 := by omega
    subst i
    decide
  · intro i small
    interval_cases i
    · exact one
    · exact two
    · exact three

theorem incorrect_pivot_rejected :
    checkRow clauses 3 [.negative 1 1,.positive 0 1,.clash 2] = false := by decide

end W9061608.GraphResolution.Masks.Examples
