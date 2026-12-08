import SeedSuffixCubic
import SeedResidualRecurrence
import SeedMarkedScalar

/-! Apply the stronger coefficient to the actual sorted suffixes. -/
namespace SeedResidualWalk

open SeedValuationGrowth (positiveCount)
open SeedResidualRecurrence (loss run run_mono)

/-- If each suffix exponent is at least `b+1`, its complement has size at least
`52 * 53^b`. The factors in the suffix each contribute their residual coefficient 5001. -/
private theorem suffix {rows : List (Nat × Nat)} {A m b L : Nat}
    (form : 53^m + 1 = 2*A*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows)
    (big : ∀ v ∈ rows, 5001 * 53^v.2 ≤ v.1)
    (minimum : ∀ v ∈ rows, b+1 ≤ v.2) (exponent : b+1 ≤ m)
    (coefficient : 53^(L+1) ≤ 52*5001^rows.length) :
    b+1 + (rows.map Prod.snd).sum + L ≤ m := by
  have larger : 1 < 2*A := by
    cases A with
    | zero => simp at form
    | succ => omega
  have sign := SeedValuationSplit.sign_bound (rows.map Prod.fst) larger
    (Nat.pow_dvd_pow 53 exponent) form (by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
      obtain ⟨c, hc, h⟩ := residuals v hv
      exact Nat.dvd_trans (Nat.pow_dvd_pow 53 (minimum v hv))
        (SeedValuationSplit.row_bounds (by omega) h).2)
  have positive : 0 < 53^b := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at sign
  have complement : 52*53^b ≤ 2*A := by omega
  have product := SeedMarkedScalar.product_bound big
  have lower : 53^(b+1 + (rows.map Prod.snd).sum + L) ≤ 53^m+1 := calc
    _ = 53^(L+1)*(53^b * 53^(rows.map Prod.snd).sum) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    _ ≤ (52*5001^rows.length)*(53^b * 53^(rows.map Prod.snd).sum) :=
      Nat.mul_le_mul_right _ coefficient
    _ = (52*53^b)*(5001^rows.length * 53^(rows.map Prod.snd).sum) := by ac_rfl
    _ ≤ 2*A*(rows.map Prod.fst).prod := Nat.mul_le_mul complement product
    _ = _ := form.symm
  have pos : 0 < 53^m := Nat.pow_pos (by decide)
  have strict : 53^(b+1 + (rows.map Prod.snd).sum + L) < 53^(m+1) := by
    rw [Nat.pow_succ]
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 53)).mp strict
  omega


/-- A list of strictly positive exponents is counted in full. -/
private theorem positive_count {xs : List Nat} (positive : ∀ x ∈ xs, x ≠ 0) :
    positiveCount xs = xs.length := by
  unfold positiveCount
  rw [List.filter_eq_self.mpr (fun x hx => by simpa using positive x hx)]

private theorem walk {rows : List (Nat × Nat)} {A m U : Nat}
    (sorted : rows.Pairwise (fun a b => a.2 ≤ b.2))
    (form : 53^m+1 = 2*A*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows)
    (big : ∀ v ∈ rows, 5001 * 53^v.2 ≤ v.1)
    (caps : ∀ v ∈ rows, 3*v.2 ≤ m)
    (total : U+(rows.map Prod.snd).sum = m) :
    m ≤ run m (positiveCount (rows.map Prod.snd)) U := by
  induction rows generalizing U A with
  | nil => simpa [positiveCount, run] using Nat.le_of_eq total.symm
  | cons v rest ih =>
    have hs := List.pairwise_cons.mp sorted
    have remainder : 53^m+1 = 2*(A*v.1)*(rest.map Prod.fst).prod := by
      rw [form, List.map_cons, List.prod_cons]
      ac_rfl
    have restBound := ih hs.2 remainder (fun u hu => residuals u (List.mem_cons_of_mem v hu))
      (fun u hu => big u (List.mem_cons_of_mem v hu))
      (fun u hu => caps u (List.mem_cons_of_mem v hu))
      (U := U+v.2) (by simpa [Nat.add_assoc] using total)
    by_cases z : v.2 = 0
    · simpa [positiveCount, z] using restBound
    · have minimum : ∀ u ∈ v::rest, v.2 ≤ u.2 := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | h
        · exact Nat.le_refl _
        · exact hs.1 u h
      have head_m : v.2 ≤ m := by
        simp only [List.map_cons, List.sum_cons] at total
        omega
      have tailcount : positiveCount (rest.map Prod.snd) = rest.length := by
        rw [positive_count, List.length_map]
        intro u hu
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
        have := hs.1 w hw
        omega
      have cnt : positiveCount ((v::rest).map Prod.snd) = rest.length+1 := by
        simp [positiveCount, z] at tailcount ⊢
        omega
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero z
      have h := suffix (b := b) form residuals big
        (fun w hw => by simpa only [hb] using minimum w hw) (by simpa only [hb] using head_m)
        (SeedResidualRecurrence.loss_le (r := (v::rest).length) (by simp))
      simp only [List.length_cons] at h
      have step : U+v.2 ≤ 2*U-loss (rest.length+1) := by omega
      rw [tailcount] at restBound
      rw [cnt, run]
      have cap := caps v (List.mem_cons_self ..)
      have both : U+v.2 ≤ min (U+m/3) (2*U-loss (rest.length+1)) :=
        Nat.le_min_of_le_of_le (by omega) step
      exact Nat.le_trans restBound (run_mono m rest.length both)

/-- The scalar product and the suffix recurrence constrain the same count of positive rows. -/
theorem from_rows {rows : List (Nat × Nat)} {m p P : Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows)
    (big : ∀ v ∈ rows, 5001 * 53^v.2 ≤ v.1)
    (marked : (p,0) ∈ rows) (lower : P ≤ p) :
    ∃ t, m ≤ run m t (m-(rows.map Prod.snd).sum) ∧
      2*P*5001^t ≤ 53^(m-(rows.map Prod.snd).sum)+1 ∧ (rows.map Prod.snd).sum ≤ m := by
  obtain ⟨ys, perm, order, _, sum_le⟩ := SeedSuffixCubic.prepare factorization residuals marked lower
  have zero : 0 ∈ ys.map Prod.snd := List.mem_map.mpr ⟨(p,0), perm.mem_iff.mpr marked, rfl⟩
  have count := SeedValuationGrowth.count_le_pred_length zero
  rw [List.length_map, perm.length_eq] at count
  have power := Nat.pow_le_pow_right (by decide : 0 < 5001) count
  have budget := SeedMarkedScalar.marked_scalar factorization big marked lower
  have prods := (perm.map Prod.fst).prod_nat
  have sums := (perm.map Prod.snd).sum_nat
  refine ⟨positiveCount (ys.map Prod.snd), ?_, Nat.le_trans (Nat.mul_le_mul_left _ power) budget, sum_le⟩
  apply walk (rows := ys) (A := 1) order
  · simpa [prods] using factorization
  · exact fun v hv => residuals v (perm.mem_iff.mp hv)
  · exact fun v hv => big v (perm.mem_iff.mp hv)
  · exact fun v hv => SeedSuffixCubic.row_cap factorization residuals (perm.mem_iff.mp hv)
  · omega

end SeedResidualWalk
