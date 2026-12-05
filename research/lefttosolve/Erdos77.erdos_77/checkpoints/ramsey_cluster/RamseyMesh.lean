import RamseyDrift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp

namespace Erdos77RamseyMesh

open Filter Erdos77RamseyDrift
open scoped Topology

/-- The numerator of the normalized logarithm is nondecreasing. -/
theorem scaledLog_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    normalizedLog m * (m : ℝ) ≤ normalizedLog n * (n : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have hR : (0 : ℝ) < SimpleGraph.diagonalRamsey m := by
    exact_mod_cast hm.trans_le (Erdos77Bounds.le_diagonalRamsey m)
  unfold normalizedLog
  rw [div_mul_cancel₀ _ hm'.ne', div_mul_cancel₀ _ hn'.ne']
  exact Real.log_le_log hR (by exact_mod_cast diagonalRamsey_monotone hmn)

/-- Bracket any intermediate index between its sampled endpoints. -/
theorem bracket {l n u : ℕ} (hl : 0 < l) (hln : l ≤ n) (hnu : n ≤ u) :
    normalizedLog l * ((l : ℝ) / (u : ℝ)) ≤ normalizedLog n ∧
    normalizedLog n ≤ normalizedLog u * ((u : ℝ) / (l : ℝ)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hu' : (0 : ℝ) < u := by exact_mod_cast (hl.trans_le (hln.trans hnu))
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hu']
    exact (scaledLog_mono hl hln).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hnu) (normalizedLog_nonneg n))
  · rw [← mul_div_assoc, le_div_iff₀ hl']
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hln) (normalizedLog_nonneg n)).trans
      (scaledLog_mono (hl.trans_le hln) hnu)

private def slot (p : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun t => p t ≤ n) n

private theorem tendsto_slot (p : ℕ → ℕ) : Tendsto (slot p) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max b (p b))] with n hn
  exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)

private theorem slot_bounds (p : ℕ → ℕ) (hp : StrictMono p) {n : ℕ} (h : p 0 ≤ n) :
    p (slot p n) ≤ n ∧ n ≤ p (slot p n + 1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun t => p t ≤ n) (Nat.zero_le n) h
  · by_contra! hh
    have hk := hp.id_le (slot p n + 1)
    have hk' : slot p n + 1 ≤ n := hk.trans hh.le
    exact Nat.findGreatest_is_greatest (P := fun t => p t ≤ n)
      (Nat.lt_succ_self (slot p n)) hk' hh.le

/-- Convergence of the actual normalized Ramsey logarithm can be tested on any
strictly increasing mesh whose adjacent sample ratio tends to one. -/
theorem log_tendsto_iff_mesh (p : ℕ → ℕ) (hp : StrictMono p)
    (hr : Tendsto (fun k => (p (k + 1) : ℝ) / (p k : ℝ)) atTop (𝓝 1)) (L : ℝ) :
    Tendsto normalizedLog atTop (𝓝 L) ↔ Tendsto (fun k => normalizedLog (p k)) atTop (𝓝 L) := by
  constructor
  · intro h
    exact h.comp hp.tendsto_atTop
  · intro h
    have hs := tendsto_slot p
    have hs' := (tendsto_add_atTop_nat 1).comp hs
    have hr' : Tendsto (fun n => (p (slot p n) : ℝ) / (p (slot p n + 1) : ℝ)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, inv_div, inv_one] using
        (hr.comp hs).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have hlo : Tendsto (fun n => normalizedLog (p (slot p n)) *
        ((p (slot p n) : ℝ) / (p (slot p n + 1) : ℝ))) atTop (𝓝 L) := by
      simpa only [Function.comp_def, mul_one] using (h.comp hs).mul hr'
    have hhi : Tendsto (fun n => normalizedLog (p (slot p n + 1)) *
        ((p (slot p n + 1) : ℝ) / (p (slot p n) : ℝ))) atTop (𝓝 L) := by
      simpa only [Function.comp_def, mul_one] using (h.comp hs').mul (hr.comp hs)
    have hbr : ∀ᶠ n : ℕ in atTop,
        normalizedLog (p (slot p n)) * ((p (slot p n) : ℝ) / (p (slot p n + 1) : ℝ)) ≤ normalizedLog n ∧
        normalizedLog n ≤ normalizedLog (p (slot p n + 1)) *
          ((p (slot p n + 1) : ℝ) / (p (slot p n) : ℝ)) := by
      filter_upwards [eventually_ge_atTop (p 0), hs.eventually_ge_atTop 1] with n hn hslot
      obtain ⟨hl, hu⟩ := slot_bounds p hp hn
      exact bracket (hslot.trans (hp.id_le (slot p n))) hl hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hbr.mono (fun _ h' => h'.1)) (hbr.mono (fun _ h' => h'.2))

theorem root_tendsto_iff_mesh (p : ℕ → ℕ) (hp : StrictMono p)
    (hr : Tendsto (fun k => (p (k + 1) : ℝ) / (p k : ℝ)) atTop (𝓝 1)) (L : ℝ) :
    Tendsto normalizedRoot atTop (𝓝 L) ↔ Tendsto (fun k => normalizedRoot (p k)) atTop (𝓝 L) := by
  constructor
  · exact fun h => h.comp hp.tendsto_atTop
  · intro h
    have hL : 1 ≤ L := le_of_tendsto_of_tendsto' tendsto_const_nhds h
      (fun k => (normalizedRoot_mem_Icc (p k)).1)
    have hpos : 0 < L := zero_lt_one.trans_le hL
    have hslog : Tendsto (fun k => normalizedLog (p k)) atTop (𝓝 (Real.log L)) := by
      simpa only [Function.comp_def, normalizedRoot_eq_exp, Real.log_exp] using
        (Real.continuousAt_log hpos.ne').tendsto.comp h
    have hall := (log_tendsto_iff_mesh p hp hr (Real.log L)).2 hslog
    simpa only [Function.comp_def, ← normalizedRoot_eq_exp, Real.exp_log hpos] using
      Real.continuous_exp.continuousAt.tendsto.comp hall

private theorem square_ratio : Tendsto (fun k : ℕ =>
    (((k + 1) ^ 2 : ℕ) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hb : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / k) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hsq : Tendsto (fun k : ℕ => ((1 : ℝ) + 1 / k) ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using hb.pow 2
  apply hsq.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  push_cast
  field_simp [hk'] <;> ring

/-- The square-index test for the exact sequence in Erdős 77. -/
theorem root_tendsto_iff_squares (L : ℝ) :
    Tendsto normalizedRoot atTop (𝓝 L) ↔ Tendsto (fun k : ℕ => normalizedRoot (k ^ 2)) atTop (𝓝 L) := by
  exact root_tendsto_iff_mesh (fun k => k ^ 2)
    (fun _ _ h => Nat.pow_lt_pow_left h (by decide)) square_ratio L

end Erdos77RamseyMesh

#print axioms Erdos77RamseyMesh.scaledLog_mono
#print axioms Erdos77RamseyMesh.bracket
#print axioms Erdos77RamseyMesh.log_tendsto_iff_mesh
#print axioms Erdos77RamseyMesh.root_tendsto_iff_mesh
#print axioms Erdos77RamseyMesh.root_tendsto_iff_squares
