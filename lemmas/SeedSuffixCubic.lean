import SeedSuffixBudget
import SingleDonorCap

/-!
# Cubic cap on each step of the level-18 suffix recurrence

Extracting a single actual factor of the seed product gives `3*s ≤ m`
from the two complementary divisibilities. Both that bound and the
coefficient-aware suffix bound constrain the same next exponent.
-/
namespace SeedSuffixCubic

open SeedValuationGrowth (positiveCount)
open SeedSuffixRecurrence (loss)

/-- Each occurrence in the row list admits an actual complementary product. -/
theorem row_cap {rows : List (Nat × Nat)} {m : Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows) {v : Nat × Nat} (hv : v ∈ rows) :
    3 * v.2 ≤ m := by
  obtain ⟨left, right, eqn⟩ := List.append_of_mem hv
  have split : 53^m+1 =
      2*v.1*((left.map Prod.fst).prod * (right.map Prod.fst).prod) := by
    rw [factorization, eqn]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    ac_rfl
  obtain ⟨c, hc, h⟩ := residuals v hv
  exact SingleDonorCap.cubic_donor_cap split h hc

/-- A sorted representation and the marked-row budget for its actual count. -/
theorem prepare {rows : List (Nat × Nat)} {m p P : Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows) (marked : (p,0) ∈ rows) (lower : P ≤ p) :
    ∃ ys : List (Nat × Nat), ys.Perm rows ∧ ys.Pairwise (fun a b => a.2 ≤ b.2) ∧
      2*P*2057^(positiveCount (ys.map Prod.snd)) ≤ 53^(m-(rows.map Prod.snd).sum)+1 ∧
      (rows.map Prod.snd).sum ≤ m := by
  let le (a b : Nat × Nat) := decide (a.2 ≤ b.2)
  let ys := rows.mergeSort le
  have perm : ys.Perm rows := List.mergeSort_perm rows le
  have order : ys.Pairwise (fun a b => a.2 ≤ b.2) := by
    have transitive (a b c : Nat × Nat) (hab : le a b = true) (hbc : le b c = true) :
        le a c = true :=
      decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    have total (a b : Nat × Nat) : le a b || le b a := by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact Nat.le_total _ _
    simpa only [ys, le, decide_eq_true_eq] using List.pairwise_mergeSort transitive total rows
  obtain ⟨_, _, _, sum_le⟩ := SeedSuffixBudget.from_rows factorization residuals marked lower
  have zero : 0 ∈ ys.map Prod.snd := List.mem_map.mpr ⟨(p,0), perm.mem_iff.mpr marked, rfl⟩
  have count := SeedValuationGrowth.count_le_pred_length zero
  rw [List.length_map, perm.length_eq] at count
  have power := Nat.pow_le_pow_right (by decide : 0 < 2057) count
  have budget := NonDonorBudget.distinguished_product_bound rows p P residuals marked lower
  refine ⟨ys, perm, order, ?_, sum_le⟩
  apply Nat.le_of_mul_le_mul_right (c := 53^(rows.map Prod.snd).sum)
  · calc
      _ ≤ 2*P*2057^(rows.length-1)*53^(rows.map Prod.snd).sum :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ power)
      _ = 2*(P*2057^(rows.length-1)*53^(rows.map Prod.snd).sum) := by ac_rfl
      _ ≤ 2*(rows.map Prod.fst).prod := Nat.mul_le_mul_left 2 budget
      _ = 53^m+1 := factorization.symm
      _ ≤ (53^(m-(rows.map Prod.snd).sum)+1)*53^(rows.map Prod.snd).sum := by
        rw [Nat.add_one_mul, ← Nat.pow_add, Nat.sub_add_cancel sum_le]
        have : 0 < 53^(rows.map Prod.snd).sum := Nat.pow_pos (by decide)
        omega
  · exact Nat.pow_pos (by decide)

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

/-- A list of strictly positive exponents is counted in full. -/
private theorem positive_count {xs : List Nat} (positive : ∀ x ∈ xs, x ≠ 0) :
    positiveCount xs = xs.length := by
  unfold positiveCount
  rw [List.filter_eq_self.mpr (fun x hx => by simpa using positive x hx)]

private theorem walk {rows : List (Nat × Nat)} {A m U : Nat}
    (sorted : rows.Pairwise (fun a b => a.2 ≤ b.2))
    (form : 53^m+1 = 2*A*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows)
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
      have h := SeedSuffixEstimate.suffix (b := b) form residuals
        (fun w hw => by simpa only [hb] using minimum w hw) (by simpa only [hb] using head_m)
        (SeedSuffixRecurrence.loss_le (r := (v::rest).length) (by simp))
      simp only [List.length_cons] at h
      have step : U+v.2 ≤ 2*U-loss (rest.length+1) := by omega
      rw [tailcount] at restBound
      rw [cnt, run]
      have cap := caps v (List.mem_cons_self ..)
      have both : U+v.2 ≤ min (U+m/3) (2*U-loss (rest.length+1)) :=
        Nat.le_min_of_le_of_le (by omega) step
      exact Nat.le_trans restBound (run_mono m rest.length both)

/-- The marked zero row bounds the same positive-row count that drives the cubic walk. -/
theorem counted_run {rows : List (Nat × Nat)} {m p P : Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows) (marked : (p,0) ∈ rows) (lower : P ≤ p) :
    ∃ t ≤ rows.length-1, m ≤ run m t (m-(rows.map Prod.snd).sum) ∧
      2*P*2057^t ≤ 53^(m-(rows.map Prod.snd).sum)+1 ∧ (rows.map Prod.snd).sum ≤ m := by
  obtain ⟨ys, perm, order, budget, sum_le⟩ := prepare factorization residuals marked lower
  have prods := (perm.map Prod.fst).prod_nat
  have sums := (perm.map Prod.snd).sum_nat
  have zero : 0 ∈ ys.map Prod.snd :=
    List.mem_map.mpr ⟨(p,0), perm.mem_iff.mpr marked, rfl⟩
  have count := SeedValuationGrowth.count_le_pred_length zero
  rw [List.length_map, perm.length_eq] at count
  refine ⟨positiveCount (ys.map Prod.snd), count, ?_, budget, sum_le⟩
  apply walk (rows := ys) (A := 1) order
  · simpa [prods] using factorization
  · exact fun v hv => residuals v (perm.mem_iff.mp hv)
  · exact fun v hv => row_cap factorization residuals (perm.mem_iff.mp hv)
  · omega

/-- The real rows satisfy the cubic-capped recurrence with the same positive
row count as in the marked-row product bound. -/
theorem from_rows {rows : List (Nat × Nat)} {m p P : Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows) (marked : (p,0) ∈ rows) (lower : P ≤ p) :
    ∃ t, m ≤ run m t (m-(rows.map Prod.snd).sum) ∧
      2*P*2057^t ≤ 53^(m-(rows.map Prod.snd).sum)+1 ∧ (rows.map Prod.snd).sum ≤ m := by
  obtain ⟨t, _, walkBound, budget, sumBound⟩ :=
    counted_run factorization residuals marked lower
  exact ⟨t, walkBound, budget, sumBound⟩

private theorem excluded {P m t D cap cutoff : Nat}
    (hrun : m ≤ run m t D) (hbudget : 2*P*2057^t ≤ 53^D+1)
    (hcut : 53^cap+1 < 2*P*2057^cutoff)
    (finite : ∀ i : Fin cutoff, run m i.val cap < m) : cap < D := by
  by_cases yes : cap < D
  · exact yes
  · have smaller : D ≤ cap := by omega
    have powerD := Nat.pow_le_pow_right (by decide : 0 < 53) smaller
    have ht : t < cutoff := by
      by_cases lt : t < cutoff
      · exact lt
      · have term := Nat.mul_le_mul_left (2*P)
            (Nat.pow_le_pow_right (by decide : 0 < 2057) (show cutoff ≤ t by omega))
        omega
    have larger := run_mono m t smaller
    have short := finite ⟨t, ht⟩
    change run m t cap < m at short
    omega

/-- With the ordinary marked lower bound, a pure component loses at least 37. -/
theorem pure {D t : Nat} (h : 262144 ≤ run 262144 t D)
    (budget : 2*34359738370*2057^t ≤ 53^D+1) : 37 ≤ D :=
  excluded (cap := 36) (cutoff := 16) h budget (by decide +kernel) (by decide +kernel)

/-- The stronger marked lower bound forces a triple component to lose at least 42. -/
theorem triple_large {D t : Nat} (h : 786432 ≤ run 786432 t D)
    (budget : 2*786432000000002*2057^t ≤ 53^D+1) : 42 ≤ D :=
  excluded (cap := 41) (cutoff := 17) h budget (by decide +kernel) (by decide +kernel)

end SeedSuffixCubic
