import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Order.Interval.Finset.Nat

open Filter Topology

namespace Erdos25.SingleRay

/-- Number of positive indices k whose delayed ray point r + k*q is at most N. -/
def count (q r N : ℕ) : ℕ := (N - r) / q

theorem index_iff {q r N k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    r + k * q ≤ N ↔ k ≤ count q r N := by
  rw [count, Nat.le_div_iff_mul_le hq]
  have hprod : 0 < k * q := Nat.mul_pos hk hq
  omega

theorem count_mul_le (q r N : ℕ) : count q r N * q ≤ N := by
  exact (Nat.div_mul_le_self (N - r) q).trans (Nat.sub_le _ _)

theorem le_count_mul_add {q : ℕ} (hq : 0 < q) (r N : ℕ) :
    N ≤ count q r N * q + (r + q) := by
  have he := Nat.mod_add_div (N - r) q
  have hm := Nat.mod_lt (N - r) hq
  rw [Nat.mul_comm q _] at he
  unfold count
  omega

/-- Pointwise normalized budget, also at N=0 for Lean's total division. -/
theorem normalized_le {q : ℕ} (hq : 0 < q) (r N : ℕ) :
    (count q r N : ℝ) / (N : ℝ) ≤ 1 / (q : ℝ) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  by_cases hN : N = 0
  · subst N
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    apply (div_le_div_iff₀ hNr hqr).2
    rw [one_mul]
    exact_mod_cast count_mul_le q r N

theorem normalized_lower {q N : ℕ} (hq : 0 < q) (hN : 0 < N) (r : ℕ) :
    1 / (q : ℝ) - ((r + q : ℕ) : ℝ) / (q : ℝ) / (N : ℝ) ≤
      (count q r N : ℝ) / (N : ℝ) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [sub_le_iff_le_add, ← add_div]
  apply (div_le_div_iff₀ hqr hNr).2
  rw [one_mul, add_mul, div_mul_cancel₀ _ hqr.ne']
  exact_mod_cast le_count_mul_add hq r N

/-- A delayed residue has natural density 1/q. The limit even permits noncanonical r. -/
theorem tendsto_normalized {q : ℕ} (hq : 0 < q) (r : ℕ) :
    Tendsto (fun N : ℕ => (count q r N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (q : ℝ))) := by
  have hzero : Tendsto (fun N : ℕ => ((r + q : ℕ) : ℝ) / (q : ℝ) / (N : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hc : Tendsto (fun _ : ℕ => 1 / (q : ℝ)) atTop (𝓝 (1 / (q : ℝ))) :=
    tendsto_const_nhds
  have hlow : Tendsto
      (fun N : ℕ => 1 / (q : ℝ) - ((r + q : ℕ) : ℝ) / (q : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (q : ℝ))) := by
    simpa only [sub_zero] using hc.sub hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hc
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact normalized_lower hq hN r
  · exact Filter.Eventually.of_forall (normalized_le hq r)

/-- Exact finite count of the physical activated residue in [1,N]. -/
theorem physical_card {q r : ℕ} (hq : 0 < q) (hr : r < q) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => q ≤ n ∧ n % q = r)).card = count q r N := by
  have hinj : Function.Injective (fun k : ℕ => r + k * q) := by
    intro u v he
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel he)
  have hsets : (Finset.Icc 1 N).filter (fun n => q ≤ n ∧ n % q = r) =
      (Finset.Icc 1 (count q r N)).image (fun k => r + k * q) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hn⟩, hqn, hmod⟩
      have hk : 0 < n / q := Nat.div_pos hqn hq
      have he := Nat.mod_add_div n q
      rw [hmod, Nat.mul_comm q (n / q)] at he
      refine ⟨n / q, ⟨hk, (index_iff hq hk).mp ?_⟩, he⟩
      omega
    · rintro ⟨k, ⟨hk, hbound⟩, rfl⟩
      have hn := (index_iff hq hk).mpr hbound
      have hqk : q ≤ k * q := by simpa using Nat.mul_le_mul_right q hk
      exact ⟨⟨by omega, hn⟩, by omega, by simp [Nat.add_mod, Nat.mod_eq_of_lt hr]⟩
  rw [hsets, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  omega

#print axioms physical_card

#print axioms normalized_le
#print axioms tendsto_normalized

end Erdos25.SingleRay
