-- Append after FiniteLaplace.lean to compile the cumulative word-count bridge.
namespace OMA.CoinAnalytic489584

theorem weightedPrefix_point (r : ℝ) (v T : ℕ) :
    weightedPrefix r T (fun n => if v ≤ n then 1 else 0) =
      if v ≤ T then r ^ v else 0 := by
  induction T with
  | zero =>
    by_cases hz : v = 0
    · subst v
      simp [weightedPrefix]
    · simp [weightedPrefix, hz]
  | succ T ih =>
    rw [weightedPrefix_succ, ih]
    by_cases h : v ≤ T
    · simp [h, Nat.le_succ_of_le h]
    · by_cases h' : v ≤ T + 1
      · have hv : v = T + 1 := by omega
        subst v
        simp
      · simp [h, h']

theorem weightedPrefix_finset_sum {ι : Type*} (r : ℝ) (T : ℕ) (A : Finset ι)
    (B : ι → ℕ → ℝ) :
    weightedPrefix r T (fun n => ∑ i ∈ A, B i n) =
      ∑ i ∈ A, weightedPrefix r T (B i) := by
  classical
  calc
    _ = (1-r) * (∑ n ∈ Finset.range T, ∑ i ∈ A, B i n * r ^ n) +
          ∑ i ∈ A, B i T * r ^ T := by simp only [weightedPrefix, Finset.sum_mul]
    _ = (1-r) * (∑ i ∈ A, ∑ n ∈ Finset.range T, B i n * r ^ n) +
          ∑ i ∈ A, B i T * r ^ T := by rw [Finset.sum_comm (s := Finset.range T) (t := A)]
    _ = _ := by simp only [weightedPrefix, Finset.mul_sum, Finset.sum_add_distrib]

/-- The prefix counts may count any concrete finite set of words, with no
choice of order or bijection between words and represented values. -/
theorem weightedPrefix_count_finset {ι : Type*} (r : ℝ) (T : ℕ)
    (A : Finset ι) (v : ι → ℕ) :
    weightedPrefix r T (fun n => ((A.filter (fun i => v i ≤ n)).card : ℝ)) =
      ∑ i ∈ A.filter (fun i => v i ≤ T), r ^ v i := by
  classical
  have hcount : (fun n => ((A.filter (fun i => v i ≤ n)).card : ℝ)) =
      (fun n => ∑ i ∈ A, if v i ≤ n then (1 : ℝ) else 0) := by
    funext n
    rw [← Finset.sum_filter]
    simp
  rw [hcount, weightedPrefix_finset_sum]
  simp only [weightedPrefix_point, Finset.sum_filter]

theorem ordered_word_weight_sum (r : ℝ) (A : Finset ℕ) (H : ℕ) :
    (∑ s ∈ A, r ^ s) ^ H =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin H => A), r ^ (∑ i, w i) := by
  classical
  have hprod (w : Fin H → ℕ) (I : Finset (Fin H)) :
      (∏ i ∈ I, r ^ w i) = r ^ (∑ i ∈ I, w i) := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih => simp [hi, ih, pow_add]
  rw [Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro w _
  exact hprod w Finset.univ

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.weightedPrefix_point
#print axioms OMA.CoinAnalytic489584.weightedPrefix_finset_sum
#print axioms OMA.CoinAnalytic489584.weightedPrefix_count_finset
#print axioms OMA.CoinAnalytic489584.ordered_word_weight_sum
