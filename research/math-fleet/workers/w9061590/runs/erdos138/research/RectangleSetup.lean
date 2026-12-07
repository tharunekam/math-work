import RectangleBounds
import Modulated

namespace Erdos138Rectangle

open E138.Modulated

/-- Instantiate both windows and the normalized mass estimate using only the four size hypotheses
of Erdős 138, upper variant, second reduction. -/
theorem certified_windows {P M k : ℕ} [NeZero P] (hk : 3 ≤ k) (lo : 2 * M < P)
    (hi : P ≤ 4 * M) (big : 1024 * k * 2 ^ k ≤ P) :
    let L := M / 4
    let H := L / k
    0 < L ∧ 0 < H ∧ L ≤ P ∧ H ≤ P ∧ 2 * L + 2 * k * H ≤ M ∧
      1 / (400 * (k : ℝ)) ≤ meanR (fun x r : ZMod P => triangle L x * triangle H r) := by
  dsimp only
  have pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have coarse : 1024 * k ≤ P := (Nat.le_mul_of_pos_right (1024 * k) pow).trans big
  have bound : 20 * k ≤ M := by omega
  have positiveK : 0 < k := by omega
  have lpos : 0 < M / 4 := by omega
  have hpos : 0 < M / 4 / k := by
    apply (Nat.le_div_iff_mul_le positiveK).mpr
    omega
  have short := Nat.div_le_self (M / 4) k
  exact ⟨lpos, hpos, by omega, by omega, arithmetic_budget M k,
    normalized_mass_lower positiveK bound hi⟩

#print axioms certified_windows
end Erdos138Rectangle
