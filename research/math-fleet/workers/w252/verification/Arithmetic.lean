prelude
import Init.Tactics
import Init.Omega
import Init.Data.Nat.Div.Basic
import Init.Data.Fin.Lemmas

namespace Erdos373.Arithmetic

theorem exponent_cut {a : Nat} (ha : 16 ≤ a) : 1248 * a + 1 < 2 ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : 16 ≤ k
    · have bound := ih hk
      rw [Nat.pow_succ]
      omega
    · have eq : k = 15 := by omega
      subst k
      decide

theorem bounded_candidates : ∀ p : Fin 6, (p.val = 2 ∨ p.val = 3 ∨ p.val = 5) →
    ∀ a : Fin 16,
      let x := p.val ^ a.val
      let b := (p.val ^ 4 - 1) * (2 * a.val)
      (16 < x → x - 1 ∣ b → ¬13 ∣ x - 1 → x = 25 ∨ x = 81) ∧
      (16 < x + 1 → x + 1 ∣ b → ¬13 ∣ x + 1 → x + 1 = 25 ∨ x + 1 = 81) := by
  decide +kernel

#print axioms exponent_cut
#print axioms bounded_candidates

end Erdos373.Arithmetic
