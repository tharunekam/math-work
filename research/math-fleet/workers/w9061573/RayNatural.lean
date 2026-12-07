import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset Topology

namespace Erdos25CountableRays

/-- At stage N, tag each occupied integer by its first witness. -/
private theorem partition_mass {ι : Type*} [DecidableEq ι]
    (S : Finset ℕ) (tag : ℕ → ι) (N : ℕ) :
    (∑' i : ι, (((S.filter (fun n => tag n = i)).card : ℝ) / N)) =
      (S.card : ℝ) / N := by
  classical
  let T := S.image tag
  have hcard : (∑ i ∈ T, (S.filter (fun n => tag n = i)).card) = S.card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    have hmem : tag n ∈ T := Finset.mem_image_of_mem tag hn
    simp [hmem]
  have hs : ∀ i ∉ T, (((S.filter (fun n => tag n = i)).card : ℝ) / N) = 0 := by
    intro i hi
    have h0 : S.filter (fun n => tag n = i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n hn heq
      exact hi (heq ▸ Finset.mem_image_of_mem tag hn)
    simp [h0]
  rw [tsum_eq_sum hs]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  exact_mod_cast hcard

/-- A countable first-hit partition has natural density equal to the sum
of its limiting ray densities when its normalized counts have a summable majorant. -/
theorem countable_first_hit_density {ι : Type*} [DecidableEq ι]
    (trace : ℕ → Finset ℕ) (tag : ℕ → ι) (weight density : ι → ℝ)
    (hsum : Summable weight)
    (limit_ray : ∀ i, Tendsto
      (fun N : ℕ => (((trace N).filter (fun n => tag n = i)).card : ℝ) / N)
      atTop (𝓝 (density i)))
    (majorant : ∀ N i, (((trace N).filter (fun n => tag n = i)).card : ℝ) / N ≤ weight i) :
    Tendsto (fun N : ℕ => ((trace N).card : ℝ) / N) atTop (𝓝 (∑' i, density i)) := by
  have h := tendsto_tsum_of_dominated_convergence hsum limit_ray
    (Filter.Eventually.of_forall (fun N i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact majorant N i))
  simpa only [partition_mass] using h

/-- The positive ray with first hit lag + q has floor ((N - lag) / q)
hits through N. Define its normalized arithmetic count, including N = 0. -/
noncomputable def rayMass (lag q N : ℕ) : ℝ := (((N - lag) / q : ℕ) : ℝ) / N

private theorem ray_mul_le (lag q N : ℕ) :
    ((N - lag) / q) * q ≤ N :=
  (Nat.div_mul_le_self (N - lag) q).trans (Nat.sub_le N lag)

theorem rayMass_le (lag q N : ℕ) (hq : 0 < q) :
    rayMass lag q N ≤ 1 / (q : ℝ) := by
  by_cases hN : N = 0
  · simp [rayMass, hN]
  · have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    apply (div_le_div_iff₀ hN' hq').2
    simpa using (show ((((N - lag) / q : ℕ) : ℝ) * q ≤ (N : ℝ)) by
      exact_mod_cast ray_mul_le lag q N)

theorem tendsto_rayMass (lag q : ℕ) (hq : 0 < q) :
    Tendsto (rayMass lag q) atTop (𝓝 (1 / (q : ℝ))) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (((lag : ℝ) + q) / ε)
  refine ⟨M + 1, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hMN : (M : ℝ) < N := by exact_mod_cast (show M < N by omega)
  have hcut : (lag : ℝ) + q < (N : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hM.trans hMN)
  let c := (N - lag) / q
  have hh : N ≤ c * q + lag + q := by
    have h₁ := Nat.mod_add_div (N - lag) q
    have h₂ := Nat.mod_lt (N - lag) hq
    dsimp [c]
    rw [Nat.mul_comm q] at h₁
    omega
  have hhi : (N : ℝ) ≤ (c : ℝ) * q + lag + q := by exact_mod_cast hh
  have hlo : (c : ℝ) * q ≤ (N : ℝ) := by exact_mod_cast ray_mul_le lag q N
  change dist ((c : ℝ) / N) (1 / (q : ℝ)) < ε
  have heq : (c : ℝ) / N - 1 / q = ((c : ℝ) * q - N) / (N * q) := by
    field_simp
  rw [Real.dist_eq, heq, abs_div, abs_of_pos (mul_pos hNpos hqpos),
    abs_of_nonpos (sub_nonpos.mpr hlo)]
  apply (div_lt_iff₀ (mul_pos hNpos hqpos)).2
  nlinarith [mul_nonneg (mul_nonneg hε.le hNpos.le) (sub_nonneg.mpr hq1)]

/-- Concrete delayed arithmetic rays. The given first-hit partition and the
prefix floor formula are the only combinatorial input. The theorem derives
the infinite union's limit and every domination inequality from the periods. -/
theorem countable_delayed_ray_density {ι : Type*} [DecidableEq ι]
    (trace : ℕ → Finset ℕ) (tag : ℕ → ι) (lag period : ι → ℕ)
    (positive : ∀ i, 0 < period i)
    (summable_periods : Summable (fun i => 1 / (period i : ℝ)))
    (first_hit_counts : ∀ N i, ((trace N).filter (fun n => tag n = i)).card =
      (N - lag i) / period i) :
    Tendsto (fun N : ℕ => ((trace N).card : ℝ) / N) atTop
      (𝓝 (∑' i, 1 / (period i : ℝ))) := by
  apply countable_first_hit_density trace tag _ _ summable_periods
  · intro i
    have he : (fun N : ℕ => (((trace N).filter (fun n => tag n = i)).card : ℝ) / N) = rayMass (lag i) (period i) := by
      funext N
      rw [first_hit_counts]
      rfl
    rw [he]
    exact tendsto_rayMass (lag i) (period i) (positive i)
  · intro N i
    simpa only [first_hit_counts, rayMass] using rayMass_le (lag i) (period i) N (positive i)

#print axioms Erdos25CountableRays.countable_delayed_ray_density

/-- The trace through N of the union of the literal positive arithmetic rays. -/
noncomputable def rayUnionPrefix {ι : Type*} (lag period : ι → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => ∃ i j, n = lag i + (j + 1) * period i)

/-- A version with only disjointness, positive periods and summable reciprocal
periods as hypotheses.  No limiting statement or counting identity is assumed. -/
theorem disjoint_arithmetic_ray_union_density {ι : Type*} [Nonempty ι]
    (lag period : ι → ℕ) (positive : ∀ i, 0 < period i)
    (summable_periods : Summable (fun i => 1 / (period i : ℝ)))
    (separate : ∀ i j k t, lag i + (j + 1) * period i =
      lag k + (t + 1) * period k → i = k) :
    Tendsto (fun N : ℕ => ((rayUnionPrefix lag period N).card : ℝ) / N) atTop
      (𝓝 (∑' i, 1 / (period i : ℝ))) := by
  classical
  let tag (n : ℕ) : ι :=
    if h : ∃ i j, n = lag i + (j + 1) * period i then h.choose
    else Classical.choice (inferInstance : Nonempty ι)
  have labels (i : ι) (j : ℕ) : tag (lag i + (j + 1) * period i) = i := by
    have h : ∃ k t, lag i + (j + 1) * period i = lag k + (t + 1) * period k :=
      ⟨i, j, rfl⟩
    simp only [tag, dif_pos h]
    obtain ⟨t, ht⟩ := h.choose_spec
    exact separate _ t i j ht.symm
  apply countable_delayed_ray_density _ tag lag period positive summable_periods
  intro N i
  have hset : (rayUnionPrefix lag period N).filter (fun n => tag n = i) =
      (Finset.range ((N - lag i) / period i)).image (fun k => lag i + (k + 1) * period i) := by
    ext n
    simp only [rayUnionPrefix, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨_, hN⟩, j, k, rfl⟩, ht⟩
      have hj : j = i := (labels j k).symm.trans ht
      subst j
      refine ⟨k, ?_, rfl⟩
      apply (Nat.le_div_iff_mul_le (positive i)).2
      change (k + 1) * period i ≤ N - lag i
      omega
    · rintro ⟨k, hk, rfl⟩
      have hsmall : (k + 1) * period i ≤ N - lag i :=
        (Nat.le_div_iff_mul_le (positive i)).1 hk
      have hpos : 0 < (k + 1) * period i := Nat.mul_pos (by omega) (positive i)
      exact ⟨⟨⟨by omega, by omega⟩, i, k, rfl⟩, labels i k⟩
  have hinj : Function.Injective (fun k : ℕ => lag i + (k + 1) * period i) := by
    intro x y h
    have hx : x + 1 = y + 1 :=
      Nat.eq_of_mul_eq_mul_right (positive i) (Nat.add_left_cancel h)
    omega
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_range]

#print axioms Erdos25CountableRays.disjoint_arithmetic_ray_union_density

end Erdos25CountableRays
namespace Erdos25CountableRays

/-- Pairwise disjoint positive arithmetic rays force summability of their reciprocal periods. -/
theorem summable_disjoint_periods {ι : Type*} (lag period : ι → ℕ)
    (positive : ∀ i, 0 < period i)
    (separate : ∀ i j k t, lag i + (j + 1) * period i = lag k + (t + 1) * period k → i = k) :
    Summable (fun i => 1 / (period i : ℝ)) := by
  classical
  apply summable_of_sum_le (c := 1) (fun i => by positivity)
  intro s
  by_cases h : s.Nonempty
  · let : Nonempty {i // i ∈ s} := ⟨⟨h.choose, h.choose_spec⟩⟩
    let l : {i // i ∈ s} → ℕ := fun i => lag i
    let p : {i // i ∈ s} → ℕ := fun i => period i
    have hlim := disjoint_arithmetic_ray_union_density l p (fun i => positive i)
      (hasSum_fintype _).summable (fun i j k t eqn => Subtype.ext (separate i j k t eqn))
    have bound (N : ℕ) : ((rayUnionPrefix l p N).card : ℝ) / N ≤ 1 := by
      by_cases hn : N = 0
      · simp [hn]
      · have hpos : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
        apply (div_le_one hpos).2
        have hcard : (rayUnionPrefix l p N).card ≤ N := by
          calc
            _ ≤ (Finset.Icc 1 N).card := by
              apply Finset.card_le_card
              intro a ha
              simp only [rayUnionPrefix, Finset.mem_filter] at ha
              exact ha.1
            _ = N := by simp [Nat.card_Icc]
        exact_mod_cast hcard
    have htotal := le_of_tendsto hlim (Filter.Eventually.of_forall bound)
    rw [tsum_fintype] at htotal
    change (∑ i ∈ s.attach, 1 / (period i.val : ℝ)) ≤ 1 at htotal
    rw [Finset.sum_attach s (fun i => 1 / (period i : ℝ))] at htotal
    exact htotal
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Natural density of the union with no summability condition on the input. -/
theorem natural_density_disjoint_rays {ι : Type*} [Nonempty ι] (lag period : ι → ℕ)
    (positive : ∀ i, 0 < period i)
    (separate : ∀ i j k t, lag i + (j + 1) * period i = lag k + (t + 1) * period k → i = k) :
    Tendsto (fun N : ℕ => ((rayUnionPrefix lag period N).card : ℝ) / N) atTop
      (𝓝 (∑' i, 1 / (period i : ℝ))) :=
  disjoint_arithmetic_ray_union_density lag period positive
    (summable_disjoint_periods lag period positive separate) separate

#print axioms summable_disjoint_periods
#print axioms natural_density_disjoint_rays

end Erdos25CountableRays
