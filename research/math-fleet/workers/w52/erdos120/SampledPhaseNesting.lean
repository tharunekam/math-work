module

public import PhaseNesting
public import Mathlib.Topology.Instances.Real.Lemmas

public section

open Filter Topology

namespace Erdos120Research

/-- One increasing sequence of source indices works for every finite prefix
of the prescribed signed scales, phases, and positive tolerances. For each
prefix there are arbitrarily large integer frequencies realizing its phases. -/
theorem sample_interpolating_indices {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hzero : Tendsto a atTop (𝓝 0))
    (s θ δ : ℕ → ℝ) (hs : ∀ i, s i ≠ 0) (hδ : ∀ i, 0 < δ i) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ (n : ℕ) (T : ℝ),
      ∃ f : ℤ, 0 < f ∧ T < (f : ℝ) ∧ ∀ i ≤ n, ∃ z : ℤ,
        (z : ℝ) + θ i ≤ (f : ℝ) * (s i * a (g i)) ∧
        (f : ℝ) * (s i * a (g i)) ≤ (z : ℝ) + θ i + δ i := by
  classical
  have small (i N : ℕ) (u : ℝ) (hu : 0 < u) :
      ∃ k > N, |s i| * a k < u := by
    have hlim : Tendsto (fun k => |s i| * a k) atTop (𝓝 0) := by
      simpa using hzero.const_mul |s i|
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_lt_const hu)
    exact ⟨max M (N + 1), (Nat.lt_succ_self N).trans_le (le_max_right _ _), hM _ (le_max_left _ _)⟩
  obtain ⟨k₀, _, hk₀⟩ := small 0 0 (δ 0) (hδ 0)
  have step (i k : ℕ) :
      ∃ m > k, |s (i + 1)| * a m < δ (i + 1) * (|s i| * a k) / (1 + δ i) :=
    small (i + 1) k _ (div_pos
      (mul_pos (hδ _) (mul_pos (abs_pos.mpr (hs _)) (ha _)))
      (by linarith [hδ i]))
  let pick (i k : ℕ) := Classical.choose (step i k)
  let g (n : ℕ) : ℕ := Nat.rec k₀ (fun i k => pick i k) n
  have hinc (i : ℕ) : g i < g (i + 1) := (Classical.choose_spec (step i (g i))).1
  let c (i : ℕ) := |s i| * a (g i)
  have hc (i : ℕ) : 0 < c i := mul_pos (abs_pos.mpr (hs _)) (ha _)
  have hfirst : c 0 ≤ δ 0 := hk₀.le
  have hsep (i : ℕ) : (1 + δ i) * c (i + 1) ≤ δ (i + 1) * c i := by
    have hsmall : c (i + 1) < δ (i + 1) * c i / (1 + δ i) :=
      (Classical.choose_spec (step i (g i))).2
    rw [mul_comm]
    exact ((lt_div_iff₀ (by linarith [hδ i] : 0 < 1 + δ i)).mp hsmall).le
  let phase (i : ℕ) := if s i < 0 then -(θ i) - δ i else θ i
  refine ⟨g, strictMono_nat_of_lt_succ hinc, ?_⟩
  intro n T
  obtain ⟨f, hf, hT, hall⟩ :=
    positive_integer_interpolates_phases c phase δ n (fun i _ => hc i) hfirst
      (fun i _ => hsep i) T
  refine ⟨f, hf, hT, ?_⟩
  intro i hi
  obtain ⟨z, hL, hR⟩ := hall i hi
  by_cases hneg : s i < 0
  · simp only [phase, if_pos hneg, c, abs_of_neg hneg, neg_mul, mul_neg] at hL hR
    refine ⟨-z, ?_, ?_⟩ <;> push_cast <;> linarith
  · exact ⟨z, by simpa [phase, c, hneg, abs_of_nonneg (le_of_not_gt hneg)] using hL,
      by simpa [phase, c, hneg, abs_of_nonneg (le_of_not_gt hneg)] using hR⟩

/-- Finite-list interface, including an empty list. Repeating a signed slope
is allowed: each individual demand receives a different source index. -/
theorem finite_signed_phase_interpolation {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hzero : Tendsto a atTop (𝓝 0))
    (N : ℕ) (s θ δ : Fin N → ℝ) (hs : ∀ i, s i ≠ 0) (hδ : ∀ i, 0 < δ i) :
    ∃ g : Fin N → ℕ, StrictMono g ∧ ∀ T : ℝ,
      ∃ f : ℤ, 0 < f ∧ T < (f : ℝ) ∧ ∀ i : Fin N, ∃ z : ℤ,
        (z : ℝ) + θ i ≤ (f : ℝ) * (s i * a (g i)) ∧
        (f : ℝ) * (s i * a (g i)) ≤ (z : ℝ) + θ i + δ i := by
  let extend (F : Fin N → ℝ) (i : ℕ) := if h : i < N then F ⟨i,h⟩ else 1
  have hscale (i : ℕ) : extend s i ≠ 0 := by
    by_cases h : i < N <;> simp [extend, h, hs]
  have htol (i : ℕ) : 0 < extend δ i := by
    by_cases h : i < N <;> simp [extend, h, hδ]
  obtain ⟨g, hg, hinter⟩ :=
    sample_interpolating_indices ha hzero (extend s) (extend θ) (extend δ) hscale htol
  refine ⟨fun i => g i.val, fun i j h => hg h, ?_⟩
  intro T
  obtain ⟨f, hf, hT, hall⟩ := hinter N T
  refine ⟨f, hf, hT, ?_⟩
  intro i
  simpa [extend, i.isLt] using hall i.val i.isLt.le

end Erdos120Research

#print axioms Erdos120Research.sample_interpolating_indices
#print axioms Erdos120Research.finite_signed_phase_interpolation
