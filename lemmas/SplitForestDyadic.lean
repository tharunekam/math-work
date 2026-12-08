import Std

/-! Integer dyadic bounds for the two split level-18 forests in Erdős 1052.
The inputs are the two strict lower ratios and the joint upper ratio.
All finite comparisons are proved by the kernel. -/
namespace Erdos1052.SplitForestDyadic

set_option exponentiation.threshold 2048
set_option maxRecDepth 20000

private def P : Nat := 65 * (53 ^ 10 + 1)
private def Q : Nat := 64 * 53 ^ 10

-- This rational approximation only proposes exponents. The certificate
-- below checks its lower bound and the requisite upper-gap test exactly.
private def floorExp (d : Nat) : Nat := 572792 * d / 100000

private theorem table : ∀ j : Fin 250,
    let d := j.val
    2 ^ floorExp d ≤ 53 ^ d ∧
    (d = 0 ∨ d = 114 ∨ d = 125 ∨ d = 136 ∨
      P * 53 ^ d ≤ Q * 2 ^ (floorExp d + 1)) := by
  set_option maxHeartbeats 8000000 in
  decide

private theorem leastDyad {d b : Nat} (hd : d < 250) (hb : 53 ^ d < 2 ^ b) :
    2 ^ (floorExp d + 1) ≤ 2 ^ b := by
  have lo := (table ⟨d, hd⟩).1
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lo hb)
  exact Nat.pow_le_pow_right (by decide) h

private theorem smallOptions {d b : Nat} (hd : 0 < d) (hu : d < 250)
    (lo : 53 ^ d < 2 ^ b) (hi : Q * 2 ^ b < P * 53 ^ d) :
    d = 114 ∨ d = 125 ∨ d = 136 := by
  rcases (table ⟨d, hu⟩).2 with h | h | h | h | h
  · exact False.elim ((Nat.ne_of_gt hd) h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans h
      (Nat.mul_le_mul_left Q (leastDyad hu lo)))) hi)

private theorem individualCap {d f b c : Nat}
    (hf : 53 ^ f < 2 ^ c)
    (joint : Q * (2 ^ b * 2 ^ c) < P * (53 ^ d * 53 ^ f)) :
    Q * 2 ^ b < P * 53 ^ d := by
  apply Nat.lt_of_mul_lt_mul_right (a := 53 ^ f)
  calc
    Q * 2 ^ b * 53 ^ f ≤ Q * 2 ^ b * 2 ^ c :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hf)
    _ < P * 53 ^ d * 53 ^ f := by simpa only [Nat.mul_assoc] using joint

/-- The sum of the two positive deficits is at least 250. At the
boundary the only ordered possibilities are (114,136), (125,125), (136,114). -/
theorem deficit {d f b c : Nat} (hd : 0 < d) (hf : 0 < f)
    (hu : 53 ^ d < 2 ^ b) (hw : 53 ^ f < 2 ^ c)
    (joint : (64 * 53 ^ 10) * (2 ^ b * 2 ^ c) <
      (65 * (53 ^ 10 + 1)) * (53 ^ d * 53 ^ f)) :
    250 ≤ d + f ∧ (d + f = 250 →
      (d = 114 ∧ f = 136) ∨ (d = 125 ∧ f = 125) ∨ (d = 136 ∧ f = 114)) := by
  by_cases big : 250 < d + f
  · omega
  have du : d < 250 := by omega
  have fu : f < 250 := by omega
  have od := smallOptions hd du hu (individualCap hw joint)
  have of' := smallOptions hf fu hw (individualCap hu (by
    simpa only [P, Q, Nat.mul_comm (2 ^ c) (2 ^ b), Nat.mul_comm (53 ^ f) (53 ^ d)] using joint))
  have h := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left Q (Nat.mul_le_mul (leastDyad du hu) (leastDyad fu hw))) joint
  rcases od with rfl | rfl | rfl <;> rcases of' with rfl | rfl | rfl
  all_goals first | omega | exact False.elim ((by decide : ¬ _) h)

/-- If the binary exponent includes the seven anchor bits, lies in the
residue class 6 modulo 12, and the first normalized ratio uses B₁+1,
then the binary exponent is at least 1446. -/
theorem exponents {d f b c a : Nat} (hd : 0 < d) (hf : 0 < f)
    (hu : 53 ^ d < 2 ^ (b + 1)) (hw : 53 ^ f < 2 ^ c)
    (joint : (64 * 53 ^ 10) * (2 ^ (b + 1) * 2 ^ c) <
      (65 * (53 ^ 10 + 1)) * (53 ^ d * 53 ^ f))
    (anchors : b + c + 7 ≤ a) (residue : a % 12 = 6) :
    1431 ≤ b + c ∧ 1446 ≤ a := by
  have ds := (deficit hd hf hu hw joint).1
  have h : 2 ^ 1431 < 2 ^ ((b + 1) + c) := calc
    2 ^ 1431 < 53 ^ 250 := by decide
    _ ≤ 53 ^ (d + f) := Nat.pow_le_pow_right (by decide) ds
    _ < 2 ^ ((b + 1) + c) := by
      simp only [Nat.pow_add 53, Nat.pow_add 2 (b + 1) c]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left _ (Nat.le_of_lt hw))
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega

end Erdos1052.SplitForestDyadic
