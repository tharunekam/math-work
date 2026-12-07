import MirrorSectors
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Erdos132.MirrorSectors

noncomputable def angle (n k : ℕ) : ℝ := 2*Real.pi*k/n

/-- Coarse rational sectors suffice for all seven physical comparisons. -/
theorem angle_bounds {n k : ℕ} (hn : 0<n) (half : 2*k ≤ n) :
    (lo n k : ℝ) ≤ 2*Real.cos (angle n k) ∧
      2*Real.cos (angle n k) ≤ (hi n k : ℝ) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pi := Real.pi_pos
  have nonneg : 0 ≤ angle n k := by unfold angle; positivity
  have below (d : ℕ) (dp : 0<d) (h : d*k≤n) : angle n k ≤ 2*Real.pi/(d:ℝ) := by
    have hd : 0<(d:ℝ) := by exact_mod_cast dp
    have cast : (d:ℝ)*(k:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
    apply (div_le_div_iff₀ np hd).2
    nlinarith only [mul_le_mul_of_nonneg_left cast (show 0 ≤ 2*Real.pi by positivity)]
  have above (d : ℕ) (dp : 0<d) (h : n≤d*k) : 2*Real.pi/(d:ℝ) ≤ angle n k := by
    have hd : 0<(d:ℝ) := by exact_mod_cast dp
    have cast : (n:ℝ) ≤ (d:ℝ)*(k:ℝ) := by exact_mod_cast h
    apply (div_le_div_iff₀ hd np).2
    nlinarith only [mul_le_mul_of_nonneg_left cast (show 0 ≤ 2*Real.pi by positivity)]
  have cap : angle n k ≤ Real.pi := by simpa using below 2 (by decide) half
  have level : Real.cos (2*Real.pi/3) = -(1/2 : ℝ) := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  constructor
  · unfold lo
    split_ifs with first b c d
    · subst k; norm_num [angle]
    · have edge : angle n k ≤ Real.pi/3 := by linarith [below 6 (by decide) b]
      have a := Real.cos_le_cos_of_nonneg_of_le_pi nonneg (by linarith : Real.pi/3≤Real.pi) edge
      rw [Real.cos_pi_div_three] at a
      norm_num at * <;> linarith
    · have edge : angle n k ≤ Real.pi/2 := by linarith [below 4 (by decide) c]
      have a := Real.cos_le_cos_of_nonneg_of_le_pi nonneg (by linarith : Real.pi/2≤Real.pi) edge
      rw [Real.cos_pi_div_two] at a
      norm_num at * <;> linarith
    · have edge : angle n k ≤ 2*Real.pi/3 := by simpa using below 3 (by decide) d
      have a := Real.cos_le_cos_of_nonneg_of_le_pi nonneg (by linarith : 2*Real.pi/3≤Real.pi) edge
      rw [level] at a
      norm_num at * <;> linarith
    · have a := Real.neg_one_le_cos (angle n k)
      norm_num at * <;> linarith
  · unfold hi
    split_ifs with b c d e
    · have edge : Real.pi ≤ angle n k := by simpa using above 2 (by decide) b
      rw [le_antisymm cap edge,Real.cos_pi]
      norm_num
    · have edge : 2*Real.pi/3 ≤ angle n k := by simpa using above 3 (by decide) c
      have a := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) cap edge
      rw [level] at a
      norm_num at * <;> linarith
    · have edge : Real.pi/2 ≤ angle n k := by linarith [above 4 (by decide) d]
      have a := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) cap edge
      rw [Real.cos_pi_div_two] at a
      norm_num at * <;> linarith
    · have edge : Real.pi/3 ≤ angle n k := by linarith [above 6 (by decide) e]
      have a := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) cap edge
      rw [Real.cos_pi_div_three] at a
      norm_num at * <;> linarith
    · have a := Real.cos_le_one (angle n k)
      norm_num at * <;> linarith

private theorem map_sum_le (f g : ℕ → ℝ) (l : List ℕ) (h : ∀ k ∈ l, f k ≤ g k) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun k hk => h k (by simp [hk])))

noncomputable def harmonicGap (w : Witness) : ℝ :=
  let s := sites w.n w.a
  let other := pair s w.n w.i w.j
  let diameter := pair s w.n 4 2
  ((List.range (w.n/2+1)).map fun k =>
    let c := (frequencies other w.n w.h k : Int) - frequencies diameter w.n w.h k
    (c:ℝ) * (2*Real.cos (angle w.n k))).sum

theorem squared_gap_lower (w : Witness) (hn : 0<w.n) :
    (gap w : ℝ) ≤ harmonicGap w := by
  unfold gap harmonicGap
  push_cast
  apply map_sum_le
  intro k hk
  have bound := List.mem_range.mp hk
  have t := angle_bounds hn (by omega : 2*k ≤ w.n)
  dsimp only
  split_ifs with nonneg
  · exact mul_le_mul_of_nonneg_left t.1 (by exact_mod_cast nonneg)
  · exact mul_le_mul_of_nonpos_left t.2 (by exact_mod_cast le_of_not_ge nonneg)

end Erdos132.MirrorSectors

#print axioms Erdos132.MirrorSectors.angle_bounds
#print axioms Erdos132.MirrorSectors.squared_gap_lower
