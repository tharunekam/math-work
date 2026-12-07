import GrowingSquareMenu

namespace SunA154258.GrowingSquareMenu

private theorem one_step (i : ℕ) (hi : 0 < i) : Nat.fib (i + 1) ≤ 2 * Nat.fib i := by
  cases i with
  | zero => omega
  | succ j =>
    rw [Nat.fib_add_two]
    have h := @Nat.fib_le_fib_succ j
    omega

theorem multiplicative_step (i : ℕ) (hi : 0 < i) (L : ℕ) :
    Nat.fib (i + L) ≤ 2 ^ L * Nat.fib i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have bound := one_step (i + L) (by omega)
    rw [pow_succ]
    calc
      Nat.fib (i + (L + 1)) ≤ 2 * Nat.fib (i + L) := bound
      _ ≤ 2 * (2 ^ L * Nat.fib i) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ L * 2 * Nat.fib i := by ring

/-- Every sufficiently high size is bracketed by two consecutive terms of a fixed index progression. -/
theorem proportional_hit (s L X : ℕ) (hs : 2 ≤ s) (hL : 0 < L) (initial : Nat.fib s ≤ X) :
    ∃ k : ℕ, Nat.fib (s + k * L) ≤ X ∧ X < 2 ^ L * Nat.fib (s + k * L) := by
  have ex : ∃ k : ℕ, X < Nat.fib (s + k * L) := by
    refine ⟨X + 1, ?_⟩
    have nl : X + 1 ≤ (X + 1) * L := Nat.le_mul_of_pos_right _ hL
    have fl : (X + 1) * L ≤ Nat.fib ((X + 1) * L + 2) :=
      Nat.fib_add_two_strictMono.le_apply
    exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self X) (nl.trans fl))
      (Nat.fib_mono (by omega))
  have cross := Nat.find_spec ex
  cases h : Nat.find ex with
  | zero => rw [h] at cross; simp at cross; omega
  | succ k =>
    have before := Nat.find_min ex (show k < Nat.find ex by omega)
    rw [h] at cross
    change ¬ X < Nat.fib (s + k * L) at before
    refine ⟨k, Nat.le_of_not_gt before, ?_⟩
    refine lt_of_lt_of_le cross ?_
    rw [show s + (k + 1) * L = (s + k * L) + L by ring]
    exact multiplicative_step _ (by omega) L

/-- For every fixed B, each sufficiently large prime root admits an odd B-rough candidate
in a proportional interval strictly inside (0,m²). The square gap restriction is unnecessary. -/
theorem macroscopic_rough (B : ℕ) :
    ∃ L C : ℕ, 0 < L ∧ ∀ m : ℕ, m.Prime → C ≤ m →
      ∃ i : ℕ, 2 < i ∧ m ^ 2 ≤ 2 * residual m i ∧
        m ^ 2 < 2 ^ (L + 2) * (m ^ 2 - residual m i) ∧
        residual m i + Nat.fib i + (Nat.fib 2) ^ 2 = m ^ 2 + 2 ∧
        ∀ q : ℕ, q.Prime → q ≤ max B 2 → ¬ q ∣ residual m i := by
  let Q := (max B 2).factorial
  have : NeZero Q := ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨L, hL, period⟩ := one_progression Q
  refine ⟨L, 2 * Nat.fib (L + 2) + max B 2 + 3, hL, ?_⟩
  intro m hm size
  have hs : Nat.fib (L + 2) ≤ m ^ 2 / 2 := by
    have mLarge : m ≤ m ^ 2 := by have := hm.two_le; nlinarith
    omega
  obtain ⟨k, small, large⟩ := proportional_hit (L + 2) L (m ^ 2 / 2) (by omega) hL hs
  let i := L + 2 + k * L
  change Nat.fib i ≤ m ^ 2 / 2 at small
  change m ^ 2 / 2 < 2 ^ L * Nat.fib i at large
  have idx : i = (k + 1) * L + 2 := by dsimp [i]; ring
  have ii : 2 < i := by dsimp [i]; omega
  have fibLarge : 1 < Nat.fib i := by simpa using (Nat.fib_lt_fib (m := 2) (by decide)).2 ii
  have cap : Nat.fib i ≤ m * m + 1 := by rw [← pow_two]; omega
  have sum : residual m i + Nat.fib i = m ^ 2 + 1 := by
    simpa only [residual, pow_two] using (Nat.sub_add_cancel cap)
  have gap : Nat.fib i ≤ 2 * (m ^ 2 - residual m i) := by omega
  have mult := Nat.mul_le_mul_left (2 ^ L) gap
  refine ⟨i, ii, by omega, ?_, ?_, ?_⟩
  · rw [pow_add (2 : ℕ) L 2]
    simp only [Nat.reducePow]
    nlinarith [Nat.mod_lt (m ^ 2) (by decide : 0 < 2), Nat.mod_add_div (m ^ 2) 2]
  · rw [sum, Nat.fib_two]; ring
  · intro q hq qb div
    have qm : q ∣ Q := Nat.dvd_factorial hq.pos qb
    have fibOne : Nat.fib i ≡ 1 [MOD q] := by
      rw [idx]
      exact Nat.ModEq.of_dvd qm (period (k + 1))
    have mod : residual m i ≡ m ^ 2 [MOD q] := by
      apply Nat.ModEq.add_right_cancel fibOne
      rw [sum]
    have qr := Nat.modEq_zero_iff_dvd.mp (mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr div))
    rw [pow_two] at qr
    obtain h | h := (Nat.dvd_prime hm).mp ((hq.dvd_mul.mp qr).elim id id)
    · exact hq.ne_one h
    · omega

#print axioms macroscopic_rough
end SunA154258.GrowingSquareMenu
