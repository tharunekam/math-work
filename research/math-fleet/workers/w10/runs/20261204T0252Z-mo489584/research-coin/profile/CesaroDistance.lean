import Mathlib

open Filter Finset
open scoped Topology

namespace OMA.CoinCesaro489584

noncomputable def average (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, a n) / (N : ℝ)

theorem average_nonneg (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    0 ≤ average a N := by
  exact div_nonneg (Finset.sum_nonneg (fun n _ => ha n)) (Nat.cast_nonneg N)

theorem average_le (a : ℕ → ℝ) (h : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ h) (N : ℕ) : average a N ≤ h := by
  have hh : 0 ≤ h := (ha 0).1.trans (ha 0).2
  by_cases hn : N = 0
  · subst N
    simpa [average] using hh
  · have hp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    apply (div_le_iff₀ hp).mpr
    calc
      (∑ n ∈ Finset.range N, a n) ≤ ∑ _n ∈ Finset.range N, h :=
        Finset.sum_le_sum (fun n _ => (ha n).2)
      _ = h * (N : ℝ) := by simp [mul_comm]

theorem average_shift_difference_le (a : ℕ → ℝ) (h : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ h) (N t : ℕ) :
    |average (fun n => a (n+t)) N - average a N| ≤ (t : ℝ) * h / (N : ℝ) := by
  have hleft := Finset.sum_range_add a t N
  have hright := Finset.sum_range_add a N t
  have hleftsum : (∑ n ∈ Finset.range N, a (t+n)) =
      ∑ n ∈ Finset.range N, a (n+t) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.add_comm t n]
  have hrightsum : (∑ n ∈ Finset.range t, a (N+n)) =
      ∑ n ∈ Finset.range t, a (n+N) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Nat.add_comm N n]
  rw [Nat.add_comm t N, hleftsum] at hleft
  rw [hrightsum] at hright
  have hid :
      (∑ n ∈ Finset.range N, a (n+t)) + (∑ n ∈ Finset.range t, a n) =
      (∑ n ∈ Finset.range N, a n) + (∑ n ∈ Finset.range t, a (n+N)) := by
    linarith
  have hzero : 0 ≤ ∑ n ∈ Finset.range t, a n :=
    Finset.sum_nonneg (fun n _ => (ha n).1)
  have hzero' : 0 ≤ ∑ n ∈ Finset.range t, a (n+N) :=
    Finset.sum_nonneg (fun n _ => (ha (n+N)).1)
  have hupper : (∑ n ∈ Finset.range t, a n) ≤ (t : ℝ) * h := by
    calc
      _ ≤ ∑ _n ∈ Finset.range t, h := Finset.sum_le_sum (fun n _ => (ha n).2)
      _ = _ := by simp
  have hupper' : (∑ n ∈ Finset.range t, a (n+N)) ≤ (t : ℝ) * h := by
    calc
      _ ≤ ∑ _n ∈ Finset.range t, h := Finset.sum_le_sum (fun n _ => (ha (n+N)).2)
      _ = _ := by simp
  have hb : |(∑ n ∈ Finset.range N, a (n+t)) -
      (∑ n ∈ Finset.range N, a n)| ≤ (t : ℝ) * h := by
    apply abs_le.mpr
    constructor <;> linarith
  unfold average
  rw [← sub_div, abs_div, show |(N : ℝ)| = (N : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg N)]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg N)

theorem average_shift_difference_tendsto_zero (a : ℕ → ℝ) (h : ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ h) (t : ℕ) :
    Tendsto (fun N => average (fun n => a (n+t)) N - average a N) atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => (t : ℝ) * h / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hi :
      Tendsto (fun N : ℕ => ((t : ℝ) * h) * (N : ℝ)⁻¹) atTop (𝓝 (((t : ℝ) * h) * 0)))
  have hz := squeeze_zero
    (fun N => abs_nonneg (average (fun n => a (n+t)) N - average a N))
    (fun N => average_shift_difference_le a h ha N t) hb
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hz)

noncomputable def averagedDistance (f : ℕ → ℝ) (N i j : ℕ) : ℝ :=
  average (fun n => |f (n+i) - f (n+j)|) N

private theorem abs_difference_bounds (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h) (i j n : ℕ) :
    0 ≤ |f (n+i) - f (n+j)| ∧ |f (n+i) - f (n+j)| ≤ h := by
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  constructor <;> linarith [(hf (n+i)).1, (hf (n+i)).2, (hf (n+j)).1, (hf (n+j)).2]

theorem averagedDistance_bounds (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h) (N i j : ℕ) :
    0 ≤ averagedDistance f N i j ∧ averagedDistance f N i j ≤ h := by
  exact ⟨average_nonneg _ (fun n => (abs_difference_bounds f h hf i j n).1) N,
    average_le _ h (abs_difference_bounds f h hf i j) N⟩

theorem averagedDistance_triangle (f : ℕ → ℝ) (N i j k : ℕ) :
    averagedDistance f N i k ≤ averagedDistance f N i j + averagedDistance f N j k := by
  unfold averagedDistance average
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact Finset.sum_le_sum (fun n _ => abs_sub_le (f (n+i)) (f (n+j)) (f (n+k)))

/-- One diagonal subsequence gives every translated mean distance a limit. -/
theorem exists_distance_limits (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h) :
    ∃ (d : (ℕ × ℕ) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i j, Tendsto (fun N => averagedDistance f (φ N) i j) atTop (𝓝 (d (i,j)))) ∧
      (∀ i j, 0 ≤ d (i,j) ∧ d (i,j) ≤ h) := by
  let a (N : ℕ) (ij : ℕ × ℕ) : ℝ := averagedDistance f N ij.1 ij.2
  have hc : IsCompact (Set.Icc (fun _ : ℕ × ℕ => (0 : ℝ)) (fun _ => h)) := isCompact_Icc
  have hm (N : ℕ) : a N ∈ Set.Icc (fun _ : ℕ × ℕ => (0 : ℝ)) (fun _ => h) := by
    constructor
    · intro ij
      exact (averagedDistance_bounds f h hf N ij.1 ij.2).1
    · intro ij
      exact (averagedDistance_bounds f h hf N ij.1 ij.2).2
  obtain ⟨d, hd, φ, hφ, hlim⟩ := hc.tendsto_subseq hm
  refine ⟨d, φ, hφ, ?_, ?_⟩
  · intro i j
    exact ((continuous_apply (i,j)).tendsto d).comp hlim
  · intro i j
    exact ⟨hd.1 (i,j), hd.2 (i,j)⟩

/-- The subsequential distance is reflexive, symmetric, satisfies the triangle
inequality, and is invariant under every simultaneous natural translation. -/
theorem distance_properties_of_limits (f : ℕ → ℝ) (h : ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ h)
    (d : (ℕ × ℕ) → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ i j, Tendsto (fun N => averagedDistance f (φ N) i j) atTop (𝓝 (d (i,j)))) :
    (∀ i, d (i,i) = 0) ∧
    (∀ i j, d (i,j) = d (j,i)) ∧
    (∀ i j k, d (i,k) ≤ d (i,j) + d (j,k)) ∧
    (∀ i j t, d (i+t,j+t) = d (i,j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hz : Tendsto (fun N => averagedDistance f (φ N) i i) atTop (𝓝 0) := by
      simpa [averagedDistance, average] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique (hlim i i) hz
  · intro i j
    have he : Tendsto (fun N => averagedDistance f (φ N) i j) atTop (𝓝 (d (j,i))) := by
      simpa [averagedDistance, abs_sub_comm] using hlim j i
    exact tendsto_nhds_unique (hlim i j) he
  · intro i j k
    exact le_of_tendsto_of_tendsto (hlim i k) ((hlim i j).add (hlim j k))
      (Filter.Eventually.of_forall (fun N => averagedDistance_triangle f (φ N) i j k))
  · intro i j t
    have hs := (average_shift_difference_tendsto_zero
      (fun n => |f (n+i)-f (n+j)|) h (abs_difference_bounds f h hf i j) t).comp hφ.tendsto_atTop
    have hz : Tendsto (fun N => averagedDistance f (φ N) (i+t) (j+t) -
        averagedDistance f (φ N) i j) atTop (𝓝 0) := by
      simpa [averagedDistance, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
    have he := tendsto_nhds_unique ((hlim (i+t) (j+t)).sub (hlim i j)) hz
    linarith

end OMA.CoinCesaro489584

#print axioms OMA.CoinCesaro489584.average_shift_difference_le
#print axioms OMA.CoinCesaro489584.average_shift_difference_tendsto_zero
#print axioms OMA.CoinCesaro489584.exists_distance_limits
#print axioms OMA.CoinCesaro489584.distance_properties_of_limits
