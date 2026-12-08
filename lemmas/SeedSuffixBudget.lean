import SeedSuffixEstimate
import SeedSuffixRecurrence
import SeedValuationGrowth
import NonDonorBudget

/-! Integrate the coefficient-aware suffix bound over the sorted seed rows. -/

namespace SeedSuffixBudget

open SeedValuationGrowth (positiveCount)
open SeedSuffixRecurrence (run loss)

/-- A list of strictly positive exponents is counted in full. -/
private theorem positive_count {xs : List Nat} (positive : ∀ x ∈ xs, x ≠ 0) :
    positiveCount xs = xs.length := by
  unfold positiveCount
  rw [List.filter_eq_self.mpr (fun x hx => by simpa using positive x hx)]

private theorem walk {rows : List (Nat × Nat)} {A m U : Nat}
    (sorted : rows.Pairwise (fun a b => a.2 ≤ b.2))
    (form : 53^m+1 = 2*A*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows)
    (total : U+(rows.map Prod.snd).sum = m) :
    m ≤ run (positiveCount (rows.map Prod.snd)) U := by
  induction rows generalizing U A with
  | nil => simpa [positiveCount, run] using Nat.le_of_eq total.symm
  | cons v rest ih =>
    have hs := List.pairwise_cons.mp sorted
    have remainder : 53^m+1 = 2*(A*v.1)*(rest.map Prod.fst).prod := by
      rw [form, List.map_cons, List.prod_cons]
      ac_rfl
    have restBound := ih hs.2 remainder (fun u hu => residuals u (List.mem_cons_of_mem v hu))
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
      have h := SeedSuffixEstimate.suffix (b := b) form residuals
        (fun w hw => by simpa only [hb] using minimum w hw) (by simpa only [hb] using head_m)
        (SeedSuffixRecurrence.loss_le (r := (v::rest).length) (by simp))
      simp only [List.length_cons] at h
      have step : U+v.2 ≤ 2*U-loss (rest.length+1) := by omega
      rw [tailcount] at restBound
      rw [cnt, run]
      exact Nat.le_trans restBound (SeedSuffixRecurrence.run_mono rest.length step)

/-- The actual seed rows satisfy both the suffix recurrence and the scalar budget
from the marked zero row. Retaining their common count is essential. -/
theorem from_rows {rows : List (Nat × Nat)} {m p P : Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows) (marked : (p,0) ∈ rows) (lower : P ≤ p) :
    ∃ t, m ≤ run t (m-(rows.map Prod.snd).sum) ∧
      2*P*2057^t ≤ 53^(m-(rows.map Prod.snd).sum)+1 ∧ (rows.map Prod.snd).sum ≤ m := by
  let le (a b : Nat × Nat) := decide (a.2 ≤ b.2)
  let sorted := rows.mergeSort le
  have perm : sorted.Perm rows := List.mergeSort_perm rows le
  have order : sorted.Pairwise (fun a b => a.2 ≤ b.2) := by
    have transitive (a b c : Nat × Nat) (hab : le a b = true) (hbc : le b c = true) :
        le a c = true := decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    have total (a b : Nat × Nat) : le a b || le b a := by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact Nat.le_total _ _
    simpa only [sorted, le, decide_eq_true_eq] using List.pairwise_mergeSort transitive total rows
  have sums : (sorted.map Prod.snd).sum = (rows.map Prod.snd).sum := (perm.map Prod.snd).sum_nat
  have prods : (sorted.map Prod.fst).prod = (rows.map Prod.fst).prod := (perm.map Prod.fst).prod_nat
  have prod_lower := SeedValuationSplit.valuation_product rows (by
    intro v hv
    obtain ⟨c, hc, h⟩ := residuals v hv
    exact (SeedValuationSplit.row_bounds (by omega) h).1)
  have sum_le : (rows.map Prod.snd).sum ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 53)).mp
    have pos : 0 < 53^m := Nat.pow_pos (by decide)
    exact Nat.le_trans prod_lower (by omega)
  let t := positiveCount (sorted.map Prod.snd)
  have walk_bound : m ≤ run t (m-(rows.map Prod.snd).sum) := by
    apply walk (rows := sorted) (A := 1) order
    · simpa [prods] using factorization
    · exact fun v hv => residuals v (perm.mem_iff.mp hv)
    · omega
  have zero : 0 ∈ sorted.map Prod.snd :=
    List.mem_map.mpr ⟨(p,0), perm.mem_iff.mpr marked, rfl⟩
  have count := SeedValuationGrowth.count_le_pred_length zero
  rw [List.length_map, perm.length_eq] at count
  have budget := NonDonorBudget.distinguished_product_bound rows p P residuals marked lower
  have power := Nat.pow_le_pow_right (by decide : 0 < 2057) count
  have reduced : 2*P*2057^t * 53^(rows.map Prod.snd).sum ≤ 53^m+1 := calc
    _ ≤ 2*P*2057^(rows.length-1) * 53^(rows.map Prod.snd).sum :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ power)
    _ = 2*(P*2057^(rows.length-1) * 53^(rows.map Prod.snd).sum) := by ac_rfl
    _ ≤ 2*(rows.map Prod.fst).prod := Nat.mul_le_mul_left 2 budget
    _ = _ := factorization.symm
  refine ⟨t, walk_bound, ?_, sum_le⟩
  apply Nat.le_of_mul_le_mul_right (c := 53^(rows.map Prod.snd).sum) (by
    calc
      _ ≤ 53^m+1 := reduced
      _ ≤ (53^(m-(rows.map Prod.snd).sum)+1)*53^(rows.map Prod.snd).sum := by
        rw [Nat.add_one_mul, ← Nat.pow_add, Nat.sub_add_cancel sum_le]
        have : 0 < 53^(rows.map Prod.snd).sum := Nat.pow_pos (by decide)
        omega)
  exact Nat.pow_pos (by decide)

end SeedSuffixBudget

