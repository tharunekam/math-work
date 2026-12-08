import SeedSuffixCubic

/-! The marked-row scalar budget with coefficient 5001 gives fewer
affordable positive rows for the triple exponent. -/
namespace SeedCubic5001

open SeedSuffixCubic (run run_mono)

/-- A budget for all unmarked rows applies to the actual positive-row
count produced by the cubic walk. -/
theorem from_rows {rows : List (Nat × Nat)} {m p P : Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows) (marked : (p,0) ∈ rows) (lower : P ≤ p)
    (length_budget : 2*P*5001^(rows.length-1) ≤ 53^(m-(rows.map Prod.snd).sum)+1) :
    ∃ t, m ≤ run m t (m-(rows.map Prod.snd).sum) ∧
      2*P*5001^t ≤ 53^(m-(rows.map Prod.snd).sum)+1 ∧ (rows.map Prod.snd).sum ≤ m := by
  obtain ⟨t, count, hrun, _, total⟩ := SeedSuffixCubic.counted_run factorization residuals marked lower
  refine ⟨t, hrun, ?_, total⟩
  exact Nat.le_trans (Nat.mul_le_mul_left (2*P)
    (Nat.pow_le_pow_right (by decide : 0 < 5001) count)) length_budget

private theorem excluded {P D cap t : Nat}
    (walk : 786432 ≤ run 786432 t D) (budget : 2*P*5001^t ≤ 53^D+1)
    (too_many : 53^cap+1 < 2*P*5001^17)
    (tested : ∀ i : Fin 17, run 786432 i.val cap < 786432) : cap < D := by
  by_cases done_ : cap < D
  · exact done_
  · have small : D ≤ cap := by omega
    have powD := Nat.pow_le_pow_right (by decide : 0 < 53) small
    have count : t < 17 := by
      by_cases lt : t < 17
      · exact lt
      · have big := Nat.mul_le_mul_left (2*P)
          (Nat.pow_le_pow_right (by decide : 0 < 5001) (show 17 ≤ t by omega))
        omega
    have low := tested ⟨t,count⟩
    change run 786432 t cap < 786432 at low
    have larger := run_mono 786432 t small
    omega

/-- The last affordable positive-row count attains the maximum in each sector. -/
theorem ordinary_maximum : ∀ i : Fin 17,
    let U := run 786432 i.val 42
    U ≤ 718847 ∧ (i.val=16 → U=718847) := by decide +kernel

theorem large_maximum : ∀ i : Fin 17,
    let U := run 786432 i.val 44
    U ≤ 784383 ∧ (i.val=16 → U=784383) := by decide +kernel

theorem triple {D t : Nat} (walk : 786432 ≤ run 786432 t D)
    (budget : 2*34359738370*5001^t ≤ 53^D+1) : 43 ≤ D :=
  excluded (cap := 42) walk budget (by decide +kernel)
    (fun i => Nat.lt_of_le_of_lt (ordinary_maximum i).1 (by decide))

theorem triple_large {D t : Nat} (walk : 786432 ≤ run 786432 t D)
    (budget : 2*786432000000002*5001^t ≤ 53^D+1) : 45 ≤ D :=
  excluded (cap := 44) walk budget (by decide +kernel)
    (fun i => Nat.lt_of_le_of_lt (large_maximum i).1 (by decide))

end SeedCubic5001
