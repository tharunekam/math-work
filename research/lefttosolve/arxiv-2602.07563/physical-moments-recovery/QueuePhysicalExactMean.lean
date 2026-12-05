import QueueOccupationExactMean
import QueuePhysicalMomentJet
import PathMomentBounds

noncomputable section

open Filter
open scoped Topology BigOperators

namespace WastlundQueuePhysicalExactMean

open WastlundQueueOccupationExactMean WastlundQueueOccupationNormalization
open WastlundQueueHoldingProducts WastlundQueuePhysicalMomentJet

theorem rowMean_sum (m i : ℕ) :
    rowMean m i = ∑ j ∈ Finset.range i, 1 / ((m-(j+1)+1 : ℕ) : ℝ) := by
  induction i with
  | zero => simp [rowMean]
  | succ i ih => rw [rowMean, Finset.sum_range_succ, ih]

theorem costMean_sum (m n k i : ℕ) :
    costMean m n k i =
      ∑ j ∈ Finset.range i, (∑ l ∈ Finset.range (j+1),
        1 / ((m-(l+1)+1 : ℕ) : ℝ)) / ((n-k+(j+1) : ℕ) : ℝ) := by
  induction i with
  | zero => simp [costMean]
  | succ i ih => rw [costMean, Finset.sum_range_succ, ih, rowMean_sum]

/-- On a feasible board every row reciprocal contributes at least 1/m. -/
theorem rowMean_lower {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    (i : ℝ) / m ≤ rowMean m i := by
  induction i with
  | zero => simp [rowMean]
  | succ i ih =>
    have hp : 0 < ((m-(i+1)+1 : ℕ) : ℝ) := by positivity
    have hle : ((m-(i+1)+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show m-(i+1)+1 ≤ m by omega)
    have hrec : (1:ℝ)/m ≤ 1/((m-(i+1)+1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hp hle
    rw [rowMean, Nat.cast_succ, add_div]
    exact add_le_add (ih (by omega)) hrec

theorem costMean_lower {m n k i : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (hn : k ≤ n) (hi : i ≤ k) :
    (i:ℝ)*((i:ℝ)+1)/(2*(m:ℝ)*n) ≤ costMean m n k i := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk hm)
  have hn' : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk hn)
  induction i with
  | zero => simp [costMean]
  | succ i ih =>
    let D : ℝ := ((n-k+(i+1) : ℕ) : ℝ)
    have hd : 0 < D := by dsimp [D]; positivity
    have hdle : D ≤ n := by
      dsimp [D]
      exact_mod_cast (show n-k+(i+1) ≤ n by omega)
    have hs : (0:ℝ) ≤ ((i+1 : ℕ) : ℝ) / m := by positivity
    have hrow := rowMean_lower (m := m) (i := i+1) (by omega) (by omega)
    have hinc : (((i+1 : ℕ) : ℝ)/m)/n ≤ rowMean m (i+1)/D := calc
      _ ≤ (((i+1 : ℕ) : ℝ)/m)/D := div_le_div_of_nonneg_left hs hd hdle
      _ ≤ _ := div_le_div_of_nonneg_right hrow hd.le
    rw [costMean]
    change _ ≤ costMean m n k i + rowMean m (i+1)/D
    calc
      _ = (i : ℝ) * ((i : ℝ) + 1) / (2 * (m : ℝ) * n) +
          (((i + 1 : ℕ) : ℝ) / m) / n := by
        push_cast
        field_simp [ne_of_gt hm', ne_of_gt hn'] <;> ring
      _ ≤ _ := add_le_add (ih (by omega)) hinc

/-- The derivative of the original matching integral at normalized price zero. -/
theorem physical_deriv_at_zero {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    deriv (physical m n k) 0 = (((m:ℝ)*n/k * costMean m n k k : ℝ) : ℂ) := by
  have hk0 : 0 < k := by omega
  have hm0 := lt_of_lt_of_le hk0 hm
  have hn0 := lt_of_lt_of_le hk0 hn
  let d : ℝ := (m:ℝ)*n/k
  have hd : 0 < d := by dsimp [d]; positivity
  have hball : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ < 1 := by
    change {u : ℂ | ‖u‖ < 1} ∈ 𝓝 (0:ℂ)
    simpa [Metric.ball] using (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1))
  have he : physical m n k =ᶠ[𝓝 (0:ℂ)] (fun u : ℂ => F m n k ((d:ℂ)*u) k 0) := by
    filter_upwards [hball] with u hu
    have harg : argument m n k u = (d:ℂ)*u := by simp [argument,d]
    unfold physical
    rw [harg]
    apply WastlundQueuePhysicalIntegral.integral_eq_queue hk hm hn
    change ‖(d:ℂ)*u‖ < d
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    simpa using mul_lt_mul_of_pos_left hu hd
  have hout := endpoint_hasDerivAt hk0 hm hn (le_refl k)
  have hlin : HasDerivAt (fun u : ℂ => (d:ℂ)*u) (d:ℂ) 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).const_mul (d:ℂ)
  have houter : HasDerivAt (fun z : ℂ => F m n k z k 0)
      (costMean m n k k : ℂ) ((d:ℂ)*0) := by simpa using hout
  have hcomp : HasDerivAt (fun u : ℂ => F m n k ((d:ℂ)*u) k 0)
      ((costMean m n k k : ℂ)*(d:ℂ)) 0 := by
    exact houter.comp 0 hlin
  rw [he.deriv_eq, hcomp.deriv]
  change _ = (((d * costMean m n k k : ℝ)) : ℂ)
  rw [Complex.ofReal_mul, mul_comm]

/-- The normalized physical mean dominates (k+1)/2 for every feasible board. -/
theorem registered_mean_lower {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    ((k:ℝ)+1)/2 ≤ (deriv (physical m n k) 0).re := by
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hm' : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk0 hm)
  have hn' : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hk0 hn)
  rw [physical_deriv_at_zero hk hm hn, Complex.ofReal_re]
  calc
    _ = ((m:ℝ)*n/k)*((k:ℝ)*((k:ℝ)+1)/(2*(m:ℝ)*n)) := by
      field_simp [ne_of_gt hk',ne_of_gt hm',ne_of_gt hn']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (costMean_lower hk0 hm hn (le_refl k)) (by positivity)

/-- An absolute lower bound on the variance of the normalized matching cost. -/
theorem registered_variance_rank {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) :
    (k:ℝ)/8 ≤ (deriv (deriv (physical m n k)) 0).re -
      (deriv (physical m n k) 0).re^2 := by
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hden : 0 < ((2*k-1 : ℕ):ℝ) := by exact_mod_cast (show 0<2*k-1 by omega)
  have hle : ((2*k-1 : ℕ):ℝ) ≤ 2*(k:ℝ) := by
    exact_mod_cast (show 2*k-1 ≤ 2*k by omega)
  exact (WastlundPathMoments.rank_variance_floor _ _ hk' (registered_mean_lower hk hm hn)).trans
    ((div_le_div_of_nonneg_left (sq_nonneg _) hden hle).trans (registered_variance_floor hk hm hn))

end WastlundQueuePhysicalExactMean
