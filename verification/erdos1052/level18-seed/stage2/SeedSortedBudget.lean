import SeedValuationGrowth
import SeedValuationSplit

namespace SeedSortedBudget

private theorem sum_perm {xs ys : List Nat} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem prod_perm {xs ys : List Nat} (perm : xs.Perm ys) : xs.prod = ys.prod := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sorted_prefix {rows : List (Nat × Nat)} {m : Nat}
    (sorted : rows.Pairwise (fun a b => a.2 ≤ b.2))
    (hf : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (hr : ∀ v ∈ rows, 53^v.2 ≤ v.1 ∧ 53^v.2 ∣ v.1+1)
    (hs : (rows.map Prod.snd).sum ≤ m) :
    SeedValuationGrowth.PrefixBound (m-(rows.map Prod.snd).sum) (rows.map Prod.snd) := by
  intro left a right he
  obtain ⟨pre, tail, hrows, hpre, htail⟩ := List.map_eq_append_iff.mp he
  obtain ⟨v, rest, htail', hv, hrest⟩ := List.map_eq_cons_iff.mp htail
  subst tail
  subst rows
  subst left
  subst a
  by_cases zero : v.2 = 0
  · omega
  have minimum (u) (hu : u ∈ v :: rest) : v.2 ≤ u.2 := by
    rcases List.mem_cons.mp hu with rfl | mem
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 u mem
  have hsub (u) (hu : u ∈ v :: rest) := hr u (List.mem_append_right pre hu)
  have hprod : 53^m+1 = 2*(pre.map Prod.fst).prod*((v::rest).map Prod.fst).prod := by
    simpa only [List.map_append, List.prod_append_nat, Nat.mul_assoc] using hf
  have hsum : 0 < ((v::rest).map Prod.snd).sum := by simp only [List.map_cons, List.sum_cons]; omega
  have split := SeedValuationSplit.split_min_bound hprod hsub minimum hsum
  simp only [List.map_append, List.sum_append_nat] at hs ⊢
  omega

/-- Sort any list of rows by valuation. Its positive entries can double the
running valuation budget at most once apiece, and one zero removes a doubling. -/
theorem growth_bound {rows : List (Nat × Nat)} {m : Nat} (_hm : 0 < m)
    (hf : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (hr : ∀ v ∈ rows, 53^v.2 ≤ v.1 ∧ 53^v.2 ∣ v.1+1)
    (hs : (rows.map Prod.snd).sum ≤ m) (hz : ∃ v ∈ rows, v.2=0) :
    ∃ t, t ≤ rows.length-1 ∧ m ≤ 2^t*(m-(rows.map Prod.snd).sum) := by
  let le (a b : Nat × Nat) := decide (a.2 ≤ b.2)
  let sorted := rows.mergeSort le
  have perm : sorted.Perm rows := List.mergeSort_perm rows le
  have hp : sorted.Pairwise (fun a b => a.2 ≤ b.2) := by
    have transitive (a b c : Nat × Nat) (hab : le a b = true) (hbc : le b c = true) :
        le a c = true := decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    have total (a b : Nat × Nat) : le a b || le b a := by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact Nat.le_total _ _
    simpa only [sorted, le, decide_eq_true_eq] using List.pairwise_mergeSort transitive total rows
  have sums := sum_perm (perm.map Prod.snd)
  have prods := prod_perm (perm.map Prod.fst)
  have prefixBound := sorted_prefix hp (hf.trans (congrArg (2*·) prods.symm))
    (fun v hv => hr v (perm.mem_iff.mp hv)) (sums ▸ hs)
  obtain ⟨z, mem, zero⟩ := hz
  have marked : 0 ∈ sorted.map Prod.snd := List.mem_map.mpr ⟨z, perm.mem_iff.mpr mem, zero⟩
  have count := SeedValuationGrowth.count_le_pred_length marked
  have growth := SeedValuationGrowth.growth prefixBound
  rw [List.length_map, perm.length_eq] at count
  refine ⟨_, count, ?_⟩
  rw [sums] at growth
  omega

end SeedSortedBudget
