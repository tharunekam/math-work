module

public import Mathlib.Data.Int.Log
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! The minimum relative width of a single closed periodic arc that blocks all
translations and slopes in [1,2] of the sequence 2^(-2^n) is exactly one half. -/

@[expose] public section

open Filter Topology Set

namespace Erdos120.SharpSemicircle

noncomputable def pattern (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (2 ^ n : ℕ)

/-- The closed periodic arc from 0 to ε in normalized coordinates. Translating
the hole is absorbed by the universally quantified translation b. -/
def blocks (P ε : ℝ) : Prop :=
  ∀ s ∈ Icc (1 : ℝ) 2, ∀ b : ℝ, ∃ (n : ℕ) (z : ℤ),
    (z : ℝ) ≤ (b + s * pattern n) / P ∧ (b + s * pattern n) / P ≤ (z : ℝ) + ε

private theorem pattern_zero : Tendsto pattern atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 : ℝ)/2 < 1)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  change Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ (2 ^ n : ℕ)) atTop (𝓝 0)
  simpa [one_div, inv_pow, Function.comp_def] using h

/-- With unit period a closed semicircle suffices, including at both extreme slopes. -/
theorem semicircle_blocks : blocks 1 (1/2) := by
  intro s hs b
  rcases hs with ⟨hlo, hhi⟩
  let z : ℤ := ⌊b⌋
  have hz : (z : ℝ) ≤ b := Int.floor_le _
  have hb : b < (z : ℝ) + 1 := Int.lt_floor_add_one _
  simp only [div_one]
  by_cases h : b < (z : ℝ) + 1/2
  · have ht : Tendsto (fun n => s * pattern n) atTop (𝓝 0) := by
      simpa using pattern_zero.const_mul s
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const (show (0 : ℝ) < (z : ℝ) + 1/2 - b by linarith)).exists
    have hp : 0 ≤ s * pattern n := by unfold pattern; positivity
    exact ⟨n, z, by linarith, by linarith⟩
  · have h0 : pattern 0 = 1/2 := by norm_num [pattern]
    have h1 : pattern 1 = 1/4 := by norm_num [pattern]
    by_cases h' : b + s / 2 ≤ (z : ℝ) + 1 + 1/2
    · refine ⟨0, z+1, ?_, ?_⟩ <;> rw [h0] <;> push_cast <;> linarith
    · refine ⟨1, z+1, ?_, ?_⟩ <;> rw [h1] <;> push_cast <;> linarith

private theorem power_residue (e : ℤ) :
    ∃ z : ℤ, (z : ℝ) ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ (z : ℝ) + 1/2 := by
  by_cases h : 0 ≤ e
  · lift e to ℕ using h
    exact ⟨(2:ℤ)^e, by simp, by simp⟩
  · refine ⟨0, by simpa using (zpow_pos (by norm_num : (0:ℝ) < 2) e).le, ?_⟩
    have he : e ≤ -1 := by omega
    have hl := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
    norm_num at hl ⊢
    exact hl

/-- For every proposed period, one resonant slope puts all residues into a
semicircle. A suitable translation then misses any strictly shorter closed arc. -/
theorem semicircle_necessary {P ε : ℝ} (hP : 0 < P) (hh : blocks P ε) : 1/2 ≤ ε := by
  by_contra! he
  let j := Int.log 2 P
  let d : ℝ := 2 ^ j
  have hd : 0 < d := zpow_pos (by norm_num) _
  have hlow : d ≤ P := Int.zpow_log_le_self (by decide : 1 < 2) hP
  have hu : P < d * 2 := by
    simpa [d, j, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] using
      (Int.lt_zpow_succ_log_self (by decide : 1 < 2) P)
  have hs : P / d ∈ Icc (1 : ℝ) 2 :=
    ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩
  let t := (max ε 0 + 1/2) / 2
  have ht₀ : 0 < t := by dsimp [t]; linarith [le_max_right ε 0]
  have ht₁ : ε < t := by dsimp [t]; linarith [le_max_left ε 0]
  have ht₂ : t < 1/2 := by dsimp [t]; linarith [max_lt he (by norm_num : (0:ℝ) < 1/2)]
  obtain ⟨n, z, hz, hzz⟩ := hh _ hs (P*t)
  let k : ℕ := 2 ^ n
  have hphase : (P*t + P/d * pattern n) / P = t + (2:ℝ) ^ (-j - (k:ℤ)) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast]
    change (P*t + P/d * (1 / (2 : ℝ)^k)) / P = t + d⁻¹ / (2 : ℝ)^k
    field_simp
  rw [hphase] at hz hzz
  obtain ⟨w, hw, hww⟩ := power_residue (-j-(k:ℤ))
  have ha : (z:ℝ) < (w:ℝ)+1 := by linarith
  have ha' : z < w+1 := by exact_mod_cast ha
  have hb : (w:ℝ) < (z:ℝ) := by linarith
  have hb' : w < z := by exact_mod_cast hb
  omega

theorem sharp_single_arc (ε : ℝ) : (∃ P > 0, blocks P ε) ↔ 1/2 ≤ ε := by
  constructor
  · rintro ⟨P, hP, hh⟩
    exact semicircle_necessary hP hh
  · intro he
    refine ⟨1, by norm_num, ?_⟩
    intro s hs b
    obtain ⟨n, z, hl, hu⟩ := semicircle_blocks s hs b
    exact ⟨n, z, hl, by linarith⟩

end Erdos120.SharpSemicircle

#print axioms Erdos120.SharpSemicircle.sharp_single_arc
