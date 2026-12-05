import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Erdos132.RegularChordOrder

/-- The parity p is 0 for coincident directions and 1 for a half-step rotation. -/
noncomputable def angle (n p k : ℕ) : ℝ := ((2*k+p : ℕ) : ℝ)*Real.pi/(n : ℝ)

noncomputable def sqChord (n p : ℕ) (r s : ℝ) (k : ℕ) : ℝ :=
  r^2+s^2-2*r*s*Real.cos (angle n p k)

/-- Number of representatives on the closed upper semicircle. -/
def count (n p : ℕ) : ℕ := (n+2-p)/2

theorem count_zero (n : ℕ) : count n 0 = n/2+1 := by unfold count; omega
theorem count_one (n : ℕ) : count n 1 = (n+1)/2 := by unfold count; omega

theorem angle_strict {n : ℕ} (hn : 0 < n) (p : ℕ) : StrictMono (angle n p) := by
  intro j k h
  unfold angle
  apply div_lt_div_of_pos_right _ (by exact_mod_cast hn)
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  exact_mod_cast (show 2*j+p < 2*k+p by omega)

theorem angle_mem {n p k : ℕ} (hn : 0 < n) (hp : p ≤ 1) (hk : k < count n p) :
    angle n p k ∈ Set.Icc 0 Real.pi := by
  have bound : 2*k+p ≤ n := by unfold count at hk; omega
  have hR : ((2*k+p : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast bound
  unfold angle
  constructor
  · positivity
  · apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
    calc
      _ ≤ (n : ℝ)*Real.pi := mul_le_mul_of_nonneg_right hR Real.pi_pos.le
      _ = _ := mul_comm _ _

theorem chord_strict {n p : ℕ} {r s : ℝ} (hn : 0 < n) (hp : p ≤ 1)
    (hr : 0 < r) (hs : 0 < s) :
    StrictMono (fun i : Fin (count n p) => sqChord n p r s i.val) := by
  intro i j h
  have co := Real.strictAntiOn_cos (angle_mem hn hp i.isLt) (angle_mem hn hp j.isLt)
    (angle_strict hn p (show i.val < j.val from h))
  unfold sqChord
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left co (by positivity : 0 < 2*r*s)) _

/-- Reflection across the real diameter sends phase index k to n-k-p.
The visible representative always lies in the semicircle list. -/
theorem representative {n p k : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (hk : k < n) :
    ∃ j : Fin (count n p), (j.val=k ∨ j.val=n-(k+p)) ∧
      Real.cos (angle n p j.val) = Real.cos (angle n p k) := by
  by_cases hj : k < count n p
  · exact ⟨⟨k,hj⟩,Or.inl rfl,rfl⟩
  · let j := n-(k+p)
    have possible : j < count n p := by dsimp [j]; unfold count at hj ⊢; omega
    have sum : (2*j+p)+(2*k+p) = 2*n := by dsimp [j]; omega
    have realSum : ((2*j+p : ℕ):ℝ)+((2*k+p : ℕ):ℝ) = 2*(n:ℝ) := by exact_mod_cast sum
    have nn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have reflect : angle n p j = 2*Real.pi-angle n p k := by
      apply eq_sub_iff_add_eq.mpr
      unfold angle
      rw [← add_div,← add_mul,realSum]
      field_simp [nn] <;> ring
    refine ⟨⟨j,possible⟩,Or.inr rfl,?_⟩
    change Real.cos (angle n p j) = Real.cos (angle n p k)
    rw [reflect,Real.cos_two_pi_sub]

end Erdos132.RegularChordOrder

#print axioms Erdos132.RegularChordOrder.count_zero
#print axioms Erdos132.RegularChordOrder.count_one
#print axioms Erdos132.RegularChordOrder.angle_strict
#print axioms Erdos132.RegularChordOrder.angle_mem
#print axioms Erdos132.RegularChordOrder.chord_strict
#print axioms Erdos132.RegularChordOrder.representative
