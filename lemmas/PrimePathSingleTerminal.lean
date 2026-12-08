import PrimePathCyclotomic

/-! W154's `cyclotomic-suppliers/SINGLE-TERMINAL-PARTS.md` locates a proper
divisor at index `2D−1` of the minimum-growth chain for `L = D*s` with odd
`s ≥ 3`. Here the path starts with the first indexed vertex, so its relative
index is `2D−2`. Combined with the Euler barrier, the divisibility excludes
the stated cyclotomic ratio on a single path. -/
namespace PrimePathSingleTerminal

open BranchPathGain BranchPathTail PrimePathBarrier PrimePathCyclotomic

private theorem square_factor {Y : Nat} (hY : 0 < Y) : Y + 1 ∣ Y * Y - 1 := by
  refine ⟨Y - 1, ?_⟩
  obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Y ≠ 0)
  subst Y
  simp only [Nat.succ_sub_one]
  have h : (y + 1) * (y + 1) = ((y + 1) + 1) * y + 1 := by grind
  change (y + 1) * (y + 1) - 1 = ((y + 1) + 1) * y
  rw [h, Nat.add_sub_cancel]

private theorem odd_factor (Y m : Nat) (hY : 0 < Y) : Y + 1 ∣ Y ^ (2 * m + 1) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let A := Y ^ (2 * m + 1)
    have sq := square_factor hY
    have hsq := Nat.mul_pos hY hY
    have prod := Nat.dvd_mul_left_of_dvd ih (Y * Y)
    have eqn : Y * Y * (A + 1) = (Y * Y * A + 1) + (Y * Y - 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    change Y + 1 ∣ Y * Y * (A + 1) at prod
    rw [eqn] at prod
    have two : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [two, Nat.pow_add, Nat.pow_two, Nat.mul_comm (Y ^ _)]
    exact (Nat.dvd_add_iff_left sq).mpr prod

/-- If `Y² = 2B` and `Y+1` divides `X+1`, it also divides the barrier
vertex `B(X−1)+1`. This identity supplies the exact critical divisor. -/
theorem critical_divisor {Y B X : Nat} (hY : 0 < Y) (hX : 0 < X)
    (hB : 2 * B = Y * Y) (hdiv : Y + 1 ∣ X + 1) : Y + 1 ∣ B * (X - 1) + 1 := by
  have hpos := Nat.mul_pos hY hY
  have scaled := Nat.dvd_mul_left_of_dvd hdiv B
  have sum : (B * (X - 1) + 1) + (Y * Y - 1) = B * (X + 1) := by
    have hx : X + 1 = (X - 1) + 2 := by omega
    rw [hx, Nat.mul_add, ← hB]
    omega
  exact (Nat.dvd_add_iff_left (square_factor hY)).mpr (sum ▸ scaled)

/-- At any scale `2^(k+1) ≤ X`, a single forbidden vertex at relative
depth `k` suffices to exclude the cyclotomic value on every finite path. -/
theorem ratio_lt_of_forbidden {P : Nat → Prop} {k X q : Nat} (ss : List Step) (hX : 1 < X)
    (hsize : 2 ^ (k + 1) ≤ X) (hq : 3 ≤ q) (hall : AllVertices P (2 * X - 1) ss)
    (hforbid : ¬ P (2 ^ (k + 1) * (X - 1) + 1)) :
    eulerNumerator (2 * X - 1) ss * (X ^ q + 1) <
      eulerDenominator (2 * X - 1) ss * ((X + 1) * X ^ (q - 1)) := by
  let B := 2 ^ (k + 1)
  have left : 2 ^ k * ((2 * X - 1) - 1) + 1 = B * (X - 1) + 1 := by
    rw [show (2 * X - 1) - 1 = 2 * (X - 1) by omega]
    simp [B, Nat.pow_succ, Nat.mul_assoc]
  have right : 2 ^ k * ((2 * X - 1) + 1) = B * X := by
    rw [show 2 * X - 1 + 1 = 2 * X by omega]
    simp [B, Nat.pow_succ, Nat.mul_assoc]
  have hb := PrimePathBound.euler_lt_at_forbidden (k := k) ss (by omega : 1 < 2 * X - 1)
    hall (by rw [left]; exact hforbid)
  rw [left, right] at hb
  have hc := ratio_ge_barrier (Nat.zero_lt_of_lt hX) hsize hq
  apply Nat.lt_of_mul_lt_mul_right (a := B * (X - 1) + 1)
  calc
    _ = eulerNumerator (2 * X - 1) ss * (B * (X - 1) + 1) * (X ^ q + 1) := by ac_rfl
    _ < eulerDenominator (2 * X - 1) ss * (B * X) * (X ^ q + 1) :=
      Nat.mul_lt_mul_of_pos_right hb (Nat.succ_pos _)
    _ = eulerDenominator (2 * X - 1) ss * (B * X * (X ^ q + 1)) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hc
    _ = _ := by ac_rfl

/-- For every positive D and odd s≥3, the W154 critical vertex excludes
one-path realization of the cyclotomic product for X=2^(D*s). -/
theorem odd_part_excludes_path {D s q : Nat} (ss : List Step) (hD : 0 < D) (hs : 3 ≤ s)
    (hodd : s % 2 = 1) (hq : 3 ≤ q)
    (hall : AllVertices NoProperDivisor (2 * 2 ^ (D * s) - 1) ss) :
    let X := 2 ^ (D * s)
    eulerNumerator (2 * X - 1) ss * (X ^ q + 1) <
      eulerDenominator (2 * X - 1) ss * ((X + 1) * X ^ (q - 1)) := by
  let Y := 2 ^ D
  let X := 2 ^ (D * s)
  let k := 2 * D - 2
  let B := 2 ^ (k + 1)
  have hY : 2 ≤ Y := Nat.pow_le_pow_right (n := 2) (by decide) hD
  have hXeq : X = Y ^ s := Nat.pow_mul _ _ _
  have h2s : Y * Y ≤ X := by simpa [hXeq, Nat.pow_two] using
    (Nat.pow_le_pow_right (n := Y) (by omega) (by omega : 2 ≤ s))
  have h2Y : 2 * Y ≤ Y * Y := Nat.mul_le_mul_right Y hY
  have hX : 1 < X := by omega
  have small : B ≤ X := by
    have hs' := Nat.mul_le_mul_left D hs
    exact Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega : k + 1 ≤ D * s)
  have hsq : 2 * B = Y * Y := by
    calc
      _ = 2 ^ ((k + 1) + 1) := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
      _ = 2 ^ (D + D) := congrArg (2 ^ ·) (by dsimp [k]; omega)
      _ = _ := Nat.pow_add _ _ _
  have hxdiv : Y + 1 ∣ X + 1 := by
    simpa only [hXeq, show 2 * (s / 2) + 1 = s by omega] using odd_factor Y (s / 2) (by omega)
  have hdiv := critical_divisor (by omega : 0 < Y) (by omega : 0 < X) hsq hxdiv
  have hB : 1 ≤ B := Nat.two_pow_pos _
  have large := Nat.mul_le_mul_right (X - 1) hB
  rw [Nat.one_mul] at large
  have proper : Y + 1 < B * (X - 1) + 1 := by omega
  have bad : ¬ NoProperDivisor (B * (X - 1) + 1) := fun h => h (Y + 1) (by omega) proper hdiv
  exact ratio_lt_of_forbidden (k := k) ss hX small hq hall bad

end PrimePathSingleTerminal
