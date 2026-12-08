import Init

/-! Cubic donor caps with the residual coefficient 5001 retained at each suffix. -/
namespace SeedResidualRecurrence

private def affordableLoss (budget : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if 53 ^ (k + 2) ≤ budget then k + 1 else affordableLoss budget k

/-- The largest loss with `53^(loss + 1) ≤ 52*5001^r` for a positive suffix.
The search limit `3*r` bounds the work per recursion step. -/
def loss (r : Nat) : Nat := affordableLoss (52 * 5001 ^ r) (3 * r)

private theorem affordableLoss_le {budget : Nat} (h : 53 ≤ budget) (limit : Nat) :
    53 ^ (affordableLoss budget limit + 1) ≤ budget := by
  induction limit with
  | zero => simpa [affordableLoss] using h
  | succ k ih =>
    simp only [affordableLoss]
    split
    next hle => exact hle
    next _ => exact ih

theorem loss_le {r : Nat} (hr : 0 < r) : 53 ^ (loss r + 1) ≤ 52 * 5001 ^ r := by
  apply affordableLoss_le
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 5001) (show 1 ≤ r from hr)
  exact Nat.le_trans (by decide : 53 ≤ 52 * 5001 ^ 1) (Nat.mul_le_mul_left 52 hpow)

def run (m : Nat) : Nat → Nat → Nat
  | 0, U => U
  | r+1, U => run m r (min (U+m/3) (2*U-loss (r+1)))

theorem run_mono (m t : Nat) {U V : Nat} (hle : U ≤ V) : run m t U ≤ run m t V := by
  induction t generalizing U V with
  | zero => exact hle
  | succ r ih =>
    apply ih
    apply Nat.le_min_of_le_of_le
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_right hle _)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hle) _)

private theorem excluded {P m t D cap cutoff : Nat}
    (hrun : m ≤ run m t D) (hbudget : 2*P*5001^t ≤ 53^D+1)
    (hcut : 53^cap+1 < 2*P*5001^cutoff)
    (finite : ∀ i : Fin cutoff, run m i.val cap < m) : cap < D := by
  by_cases yes : cap < D
  · exact yes
  · have smaller : D ≤ cap := by omega
    have powerD := Nat.pow_le_pow_right (by decide : 0 < 53) smaller
    have ht : t < cutoff := by
      by_cases lt : t < cutoff
      · exact lt
      · have term := Nat.mul_le_mul_left (2*P)
            (Nat.pow_le_pow_right (by decide : 0 < 5001) (show cutoff ≤ t by omega))
        omega
    have larger := run_mono m t smaller
    have short := finite ⟨t, ht⟩
    change run m t cap < m at short
    omega

theorem pure {D t : Nat} (h : 262144 ≤ run 262144 t D)
    (budget : 2*34359738370*5001^t ≤ 53^D+1) : 41 ≤ D :=
  excluded (cap := 40) (cutoff := 16) h budget (by decide +kernel) (by decide +kernel)

theorem triple {D t : Nat} (h : 786432 ≤ run 786432 t D)
    (budget : 2*34359738370*5001^t ≤ 53^D+1) : 43 ≤ D :=
  excluded (cap := 42) (cutoff := 17) h budget (by decide +kernel) (by decide +kernel)

theorem triple_large {D t : Nat} (h : 786432 ≤ run 786432 t D)
    (budget : 2*786432000000002*5001^t ≤ 53^D+1) : 46 ≤ D :=
  excluded (cap := 45) (cutoff := 17) h budget (by decide +kernel) (by decide +kernel)

end SeedResidualRecurrence

