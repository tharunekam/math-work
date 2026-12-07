import FractionalRootConstruction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

noncomputable section

open scoped BigOperators

namespace Erdos66FractionalRoot

theorem convolution_succ_endpoints (a : ℕ → ℝ) (n : ℕ) :
    convolution a a (n + 1) =
      (∑ i ∈ Finset.range n, a (i + 1) * a (n - i)) +
        a 0 * a (n + 1) + a (n + 1) * a 0 := by
  unfold convolution
  rw [Finset.sum_range_succ (f := fun i => a i * a (n + 1 - i)) (n + 1),
      Finset.sum_range_succ' (fun i => a i * a (n + 1 - i)) n]
  simp

/-- The constant coefficient fixes the sign of a nonnegative square root,
    and its other coefficients are recursively forced. -/
theorem normalized_root_unique {a b : ℕ → ℝ} (ha : a 0 = 1) (hb : b 0 = 1)
    (he : ∀ n, convolution a a n = convolution b b n) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [ha, hb]
    | succ n =>
      have hs : (∑ i ∈ Finset.range n, a (i + 1) * a (n - i)) =
          ∑ i ∈ Finset.range n, b (i + 1) * b (n - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hit := Finset.mem_range.mp hi
        rw [ih (i + 1) (by omega), ih (n - i) (by omega)]
      have h := he (n + 1)
      rw [convolution_succ_endpoints a, convolution_succ_endpoints b, hs, ha, hb] at h
      linarith

theorem root_self_zero {a g : ℕ → ℝ} (hg : g 0 = 1) (ha : 0 ≤ a 0)
    (he : convolution a a 0 = g 0) : a 0 = 1 := by
  have hs : a 0 * a 0 = 1 := by simpa [convolution, hg] using he
  have hp : (a 0 - 1) * (a 0 + 1) = 0 := by nlinarith [hs]
  rcases mul_eq_zero.mp hp with h | h <;> linarith

theorem exists_unique_fractional_square_root (g : ℕ → ℝ) (hg : g 0 = 1)
    (hn : ∀ n, 0 ≤ increment g n) (ha : Antitone (increment g)) :
    ∃! w : ℕ → ℝ, Antitone w ∧ (∀ n, 0 ≤ w n ∧ w n ≤ 1) ∧
      ∀ n, convolution w w n = g n := by
  obtain ⟨w, hw, hb, he⟩ := exists_fractional_square_root g hg hn ha
  refine ⟨w, ⟨hw, hb, he⟩, ?_⟩
  rintro b ⟨_, hbb, hbe⟩
  exact normalized_root_unique (root_self_zero hg (hbb 0).1 (hbe 0))
    (root_self_zero hg (hb 0).1 (he 0)) (fun n => (hbe n).trans (he n).symm)

def logarithmicProfile (n : ℕ) : ℝ := Real.log ((n : ℝ) + 2) / Real.log 2

theorem logarithmicProfile_increment (n : ℕ) :
    increment logarithmicProfile n =
      Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) / Real.log 2 := by
  cases n with
  | zero => simp [increment, logarithmicProfile]
  | succ n =>
    simp only [increment, logarithmicProfile, Nat.cast_succ]
    rw [← sub_div, ← Real.log_div (by positivity) (by positivity)]
    congr 3
    ring

theorem logarithmicProfile_square_root :
    ∃! w : ℕ → ℝ, Antitone w ∧ (∀ n, 0 ≤ w n ∧ w n ≤ 1) ∧
      ∀ n, convolution w w n = Real.log ((n : ℝ) + 2) / Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply exists_unique_fractional_square_root logarithmicProfile
  · simp [logarithmicProfile, ne_of_gt hlog]
  · intro n
    rw [logarithmicProfile_increment]
    apply div_nonneg _ hlog.le
    apply Real.log_nonneg
    apply (le_div_iff₀ (by positivity)).2
    linarith
  · apply antitone_nat_of_succ_le
    intro n
    simp only [logarithmicProfile_increment, Nat.cast_succ]
    apply div_le_div_of_nonneg_right _ hlog.le
    apply Real.log_le_log (by positivity)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith

end Erdos66FractionalRoot

#print axioms Erdos66FractionalRoot.exists_unique_fractional_square_root
#print axioms Erdos66FractionalRoot.logarithmicProfile_square_root

namespace Erdos66FractionalRoot

def harmonicProfile (c : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), c / (c + (i : ℝ))

theorem harmonicProfile_increment (c : ℝ) (n : ℕ) :
    increment (harmonicProfile c) n = c / (c + (n : ℝ)) := by
  cases n with
  | zero => simp [increment, harmonicProfile]
  | succ n =>
    simp only [increment, harmonicProfile, Finset.sum_range_succ]
    ring

theorem harmonicProfile_square_root (c : ℝ) (hc : 0 < c) :
    ∃! w : ℕ → ℝ, Antitone w ∧ (∀ n, 0 ≤ w n ∧ w n ≤ 1) ∧
      ∀ n, convolution w w n = harmonicProfile c n := by
  apply exists_unique_fractional_square_root (harmonicProfile c)
  · simp [harmonicProfile, ne_of_gt hc]
  · intro n
    rw [harmonicProfile_increment]
    positivity
  · apply antitone_nat_of_succ_le
    intro n
    rw [harmonicProfile_increment, harmonicProfile_increment]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    push_cast
    nlinarith

end Erdos66FractionalRoot

#print axioms Erdos66FractionalRoot.harmonicProfile_square_root
