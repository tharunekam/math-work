import SplitForestProducts

namespace Erdos1052.SplitForestDyadic

private theorem cubicIdentity {A : Nat} (hp : 0 < A) :
    (A + 1) * (A ^ 2 - A + 1) = A ^ 3 + 1 := by
  have aq : A ≤ A ^ 2 := by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right hp (by decide : 1 ≤ 2))
  have h := Nat.sub_add_cancel aq
  have h' := congrArg (fun t => A * t) h
  simp only [Nat.mul_add] at h'
  rw [Nat.pow_succ A 2]
  rw [Nat.mul_comm (A ^ 2) A]
  rw [← Nat.pow_two] at h'
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

private theorem forestValuation {g i k R u v : Nat}
    (hg : 0 < g) (hv : 0 < v) (smaller : R < 53 ^ k)
    (cancel : g * 53 ^ i * v = R * u) (euler : u ≤ g * v) :
    i < k := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 53)).mp
  apply Nat.lt_of_mul_lt_mul_right (a := g * v)
  calc
    53 ^ i * (g * v) = R * u := by rw [← cancel]; ac_rfl
    _ ≤ R * (g * v) := Nat.mul_le_mul_left _ euler
    _ < 53 ^ k * (g * v) := Nat.mul_lt_mul_of_pos_right smaller (Nat.mul_pos hg hv)

/-- For arbitrary positive forest products satisfying the exact cancellation
identities, the split component contributes at most 3k−250 factors of 53.
The ambient 53-adic exponent is e, and a is the ambient binary exponent. -/
theorem splitValuations {k A N b c i j u v w z p e a : Nat}
    (hk : 10 ≤ k) (base : 53 ^ k = A) (half : 2 * N = A + 1)
    (hv : 0 < v) (hz : 0 < z) (hpos : 0 < p) (hle : p ≤ A)
    (cancelU : 2 ^ b * 53 ^ i * v = N * u)
    (cancelW : 2 ^ c * 53 ^ j * z = (A ^ 2 - A + 1) * w)
    (uEuler : u ≤ 2 ^ b * v) (wEuler : w ≤ 2 ^ c * z)
    (uUnit : v ≤ u) (wPrime : (p + 1) * z ≤ p * w)
    (anchorProduct : 64 * (u * w) < 65 * (v * z))
    (ambient : 3 * k ≤ e) (binary : b + c + 7 ≤ a) (residue : a % 12 = 6) :
    i + j + 250 ≤ 3 * k ∧ e - 3 * k + 250 ≤ e - (i + j) ∧
      1431 ≤ b + c ∧ 1446 ≤ a := by
  have tenA : 53 ^ 10 ≤ A := base ▸ Nat.pow_le_pow_right (by decide) hk
  have ltA : 1 < A := Nat.lt_of_lt_of_le (by decide : 1 < 53 ^ 10) tenA
  have posA : 0 < A := by omega
  have A2 : 53 ^ (2 * k) = A ^ 2 := by
    rw [show 2 * k = k + k by omega, Nat.pow_add, base, Nat.pow_two]
  have A2large : A ≤ A ^ 2 := by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right posA (by decide : 1 ≤ 2))
  have ik : i < k := forestValuation (Nat.pow_pos (by decide)) hv
    (by rw [base]; omega) cancelU uEuler
  have jk : j < 2 * k := forestValuation (Nat.pow_pos (by decide)) hz
    (by rw [A2]; omega) cancelW wEuler
  let d := k - i
  let f := 2 * k - j
  have dp : 53 ^ d * 53 ^ i = A := by
    rw [← Nat.pow_add, show d + i = k by dsimp [d]; omega, base]
  have fp : 53 ^ f * 53 ^ j = A ^ 2 := by
    rw [← Nat.pow_add, show f + j = 2 * k by dsimp [f]; omega, A2]
  have U : 2 ^ (b + 1) * (A * v) = 53 ^ d * ((A + 1) * u) := by
    apply Nat.eq_of_mul_eq_mul_right (m := 53 ^ i) (Nat.pow_pos (by decide))
    calc
      _ = A * (2 * (2 ^ b * 53 ^ i * v)) := by rw [Nat.pow_succ]; ac_rfl
      _ = A * ((2 * N) * u) := by rw [cancelU]; ac_rfl
      _ = (53 ^ d * 53 ^ i) * ((A + 1) * u) := by rw [dp, half]
      _ = _ := by ac_rfl
  have W : 2 ^ c * (A ^ 2 * z) = 53 ^ f * ((A ^ 2 - A + 1) * w) := by
    apply Nat.eq_of_mul_eq_mul_right (m := 53 ^ j) (Nat.pow_pos (by decide))
    calc
      _ = A ^ 2 * (2 ^ c * 53 ^ j * z) := by ac_rfl
      _ = (53 ^ f * 53 ^ j) * ((A ^ 2 - A + 1) * w) := by rw [fp, cancelW]
      _ = _ := by ac_rfl
  have big : 53 ^ 10 ≤ A ^ 3 := Nat.le_trans tenA (by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right posA (by decide : 1 ≤ 3)))
  obtain ⟨gu, gw, joint⟩ := normalizedBounds hv hz (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide)) big (cubicIdentity posA) U W uUnit
    (leastPrimeFactorBound hpos hle wPrime) anchorProduct
  have hd : 0 < d := by dsimp [d]; omega
  have hf : 0 < f := by dsimp [f]; omega
  have D := (deficit hd hf gu gw joint).1
  have E := exponents hd hf gu gw joint binary residue
  dsimp [d, f] at D
  omega

end Erdos1052.SplitForestDyadic
