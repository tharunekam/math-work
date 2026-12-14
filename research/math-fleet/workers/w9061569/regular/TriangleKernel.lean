import Mathlib

namespace Erdos552

private theorem triangle_split_ordered (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.log a + b * Real.log b + 2 * a * Real.log 2 ≤
      (a + b) * Real.log (a + b) := by
  by_cases hz : a = 0
  · simp [hz]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  have hbp : 0 < b := hap.trans_le hab
  have hr0 : 0 ≤ a / b := div_nonneg ha hbp.le
  have hr1 : a / b ≤ 1 := (div_le_iff₀ hbp).2 (by simpa using hab)
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 1 - a / b by linarith) hr0
    (show (1 - a / b) + a / b = 1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have harg : (1 - a / b) * 1 + a / b * 2 = (a + b) / b := by
    field_simp [hbp.ne']
    <;> ring
  rw [harg, Real.log_div (by positivity : a + b ≠ 0) hbp.ne'] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hbp.le
  have heq : b * (a / b * Real.log 2) = a * Real.log 2 := by
    field_simp [hbp.ne']
    <;> ring
  rw [heq] at hmul
  have hmon : Real.log (2 * a) ≤ Real.log (a + b) :=
    Real.strictMonoOn_log.monotoneOn (by exact mul_pos (by norm_num) hap)
      (by exact add_pos hap hbp) (by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hap.ne'] at hmon
  have hamul := mul_le_mul_of_nonneg_left hmon ha
  nlinarith

theorem triangle_matching_split (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hca : c ≤ a) (hcb : c ≤ b) :
    a * Real.log a + b * Real.log b + 2 * c * Real.log 2 ≤
      (a + b) * Real.log (a + b) := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases le_total a b with hab | hba
  · have h := triangle_split_ordered a b ha hab
    have hc := mul_le_mul_of_nonneg_right hca hl
    nlinarith
  · have h := triangle_split_ordered b a hb hba
    rw [add_comm b a, add_comm (b * Real.log b) (a * Real.log a)] at h
    have hc := mul_le_mul_of_nonneg_right hcb hl
    nlinarith

inductive TriangleMatchingTree where
  | leaf (n : ℕ)
  | split (l r : TriangleMatchingTree) (cross : ℕ)

namespace TriangleMatchingTree

def size : TriangleMatchingTree → ℕ
  | .leaf n => n
  | .split l r _ => l.size + r.size

def edges : TriangleMatchingTree → ℕ
  | .leaf _ => 0
  | .split l r c => l.edges + r.edges + c

def Valid : TriangleMatchingTree → Prop
  | .leaf _ => True
  | .split l r c => l.Valid ∧ r.Valid ∧ c ≤ l.size ∧ c ≤ r.size

end TriangleMatchingTree

theorem triangle_matching_tree_bound (t : TriangleMatchingTree) (ht : t.Valid) :
    2 * (t.edges : ℝ) * Real.log 2 ≤ (t.size : ℝ) * Real.log (t.size : ℝ) := by
  induction t with
  | leaf n =>
    simp only [TriangleMatchingTree.edges, TriangleMatchingTree.size, Nat.cast_zero,
      mul_zero, zero_mul]
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  | split l r c ihl ihr =>
    rcases ht with ⟨hl, hr, hcl, hcr⟩
    have h1 := ihl hl
    have h2 := ihr hr
    have h3 := triangle_matching_split (l.size : ℝ) (r.size : ℝ) (c : ℝ)
      (by positivity) (by positivity) (by exact_mod_cast hcl) (by exact_mod_cast hcr)
    simp only [TriangleMatchingTree.size, TriangleMatchingTree.edges, Nat.cast_add]
    nlinarith

theorem triangle_weighted_basis_budget {ι : Type*} (s : Finset ι)
    (t b : ι → ℝ) (d cap total : ℝ)
    (hdeg : ∀ v ∈ s, d ≤ 2 * t v + b v)
    (htri : 2 * (∑ v ∈ s, t v) ≤ cap)
    (hfree : (∑ v ∈ s, b v) ≤ total) :
    d * (s.card : ℝ) ≤ cap + total := by
  calc
    d * (s.card : ℝ) = ∑ _v ∈ s, d := by simp [mul_comm]
    _ ≤ ∑ v ∈ s, (2 * t v + b v) :=
      Finset.sum_le_sum hdeg
    _ = 2 * (∑ v ∈ s, t v) + ∑ v ∈ s, b v := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ cap + total := add_le_add htri hfree

theorem triangle_high_coordinate_budget {ι : Type*} (s : Finset ι)
    (t : ι → ℝ) (threshold cap : ℝ)
    (h : ∀ v ∈ s, threshold ≤ t v)
    (htri : 2 * (∑ v ∈ s, t v) ≤ cap) :
    2 * threshold * (s.card : ℝ) ≤ cap := by
  have hh : threshold * (s.card : ℝ) ≤ ∑ v ∈ s, t v := by
    calc
      threshold * (s.card : ℝ) = ∑ _v ∈ s, threshold := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum h
  linarith

theorem triangle_density_rank_budget (n d k alpha rho cap : ℝ)
    (hn : 0 < n) (hd : 0 < d)
    (h : d * k ≤ cap + n * (d + alpha - rho * d)) :
    k / n ≤ 1 - rho + (cap / n + alpha) / d := by
  apply (div_le_iff₀ hn).2
  have hh : k * d ≤ cap + n * (d + alpha - rho * d) := by
    simpa [mul_comm] using h
  apply (le_of_mul_le_mul_right ?_ hd)
  have he : (1 - rho + (cap / n + alpha) / d) * n * d =
      cap + n * (d + alpha - rho * d) := by
    field_simp [hn.ne', hd.ne']
    <;> ring
  rw [he]
  exact hh

#print axioms Erdos552.triangle_matching_split
#print axioms Erdos552.triangle_matching_tree_bound
#print axioms Erdos552.triangle_weighted_basis_budget
#print axioms Erdos552.triangle_high_coordinate_budget
#print axioms Erdos552.triangle_density_rank_budget

end Erdos552
