import W863Bernstein
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact finite moments of the empirical barycentric point from an ordered word.
Summing over unconstrained letters contributes one, including when some
barycentric coordinates vanish. -/

noncomputable section

namespace W863BernsteinMoments

open OMA.S_wp_hodge_conjecture W863Bernstein
open scoped BigOperators

private def mark {d : ℕ} (i a : Fin (d+1)) : ℝ := if a = i then 1 else 0

private def count {d m : ℕ} (i : Fin (d+1)) (w : Fin m → Fin (d+1)) : ℝ :=
  ∑ r, mark i (w r)

/-- Specifying the same letter at any set of distinct positions has the
product weight for those positions. -/
private theorem selected {d m : ℕ} (x : BarySimplex d) (i : Fin (d+1))
    (T : Finset (Fin m)) :
    (∑ w : Fin m → Fin (d+1), weight x w * ∏ r ∈ T, mark i (w r)) = (x.val i)^T.card := by
  classical
  let f (r : Fin m) (a : Fin (d+1)) := x.val a * (if r ∈ T then mark i a else 1)
  have product (w : Fin m → Fin (d+1)) :
      weight x w * (∏ r ∈ T, mark i (w r)) = ∏ r, f r (w r) := by
    simp only [f, weight, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq]
  have letter (r : Fin m) : (∑ a, f r a) = if r ∈ T then x.val i else 1 := by
    by_cases hr : r ∈ T
    · simp [f, hr, mark, mul_ite]
    · simpa [f, hr] using x.property.2
  calc
    _ = ∑ w : Fin m → Fin (d+1), ∏ r, f r (w r) := Finset.sum_congr rfl fun w _ => product w
    _ = ∏ r, ∑ a, f r a := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin (d+1))) f)
    _ = ∏ r, if r ∈ T then x.val i else 1 := Finset.prod_congr rfl fun r _ => letter r
    _ = _ := by simp only [Finset.prod_ite_mem_eq, Finset.prod_const]

private theorem one_position {d m : ℕ} (x : BarySimplex d) (i : Fin (d+1)) (r : Fin m) :
    (∑ w : Fin m → Fin (d+1), weight x w * mark i (w r)) = x.val i := by
  simpa using selected x i ({r} : Finset (Fin m))

private theorem two_positions {d m : ℕ} (x : BarySimplex d) (i : Fin (d+1)) (r s : Fin m) :
    (∑ w : Fin m → Fin (d+1), weight x w * (mark i (w r) * mark i (w s))) =
      if s = r then x.val i else (x.val i)^2 := by
  by_cases h : s = r
  · subst s
    have sq (a : Fin (d+1)) : mark i a * mark i a = mark i a := by
      by_cases h : a = i <;> simp [mark, h]
    simp_rw [sq]
    simpa using one_position x i r
  · have hr : r ≠ s := Ne.symm h
    simpa [h, hr] using selected x i ({r,s} : Finset (Fin m))

private theorem count_mean {d m : ℕ} (x : BarySimplex d) (i : Fin (d+1)) :
    (∑ w : Fin m → Fin (d+1), weight x w * count i w) = (m : ℝ) * x.val i := by
  calc
    _ = ∑ w : Fin m → Fin (d+1), ∑ r, weight x w * mark i (w r) := by
      simp only [count, Finset.mul_sum]
    _ = ∑ r, ∑ w : Fin m → Fin (d+1), weight x w * mark i (w r) := Finset.sum_comm
    _ = ∑ _r : Fin m, x.val i := Finset.sum_congr rfl fun r _ => one_position x i r
    _ = _ := by simp

private theorem count_square {d m : ℕ} (x : BarySimplex d) (i : Fin (d+1)) :
    (∑ w : Fin m → Fin (d+1), weight x w * (count i w)^2) =
      (m : ℝ) * (x.val i - (x.val i)^2 + (m : ℝ)*(x.val i)^2) := by
  let g (w : Fin m → Fin (d+1)) (r s : Fin m) :=
    weight x w * (mark i (w r) * mark i (w s))
  have expand (w : Fin m → Fin (d+1)) :
      weight x w * (count i w)^2 = ∑ r, ∑ s, g w r s := by
    unfold count
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum, g]
  have row (r : Fin m) :
      (∑ s, ∑ w : Fin m → Fin (d+1), g w r s) =
        x.val i - (x.val i)^2 + (m : ℝ) * (x.val i)^2 := by
    calc
      _ = ∑ s : Fin m, ((if s = r then x.val i - (x.val i)^2 else 0) + (x.val i)^2) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [show (∑ w : Fin m → Fin (d+1), g w r s) =
          (if s = r then x.val i else (x.val i)^2) from two_positions x i r s]
        by_cases h : s = r <;> simp [h]
      _ = _ := by simp [Finset.sum_add_distrib]
  calc
    _ = ∑ w : Fin m → Fin (d+1), ∑ r, ∑ s, g w r s := Finset.sum_congr rfl fun w _ => expand w
    _ = ∑ r, ∑ w : Fin m → Fin (d+1), ∑ s, g w r s := Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ w : Fin m → Fin (d+1), g w r s :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ _r : Fin m, (x.val i - (x.val i)^2 + (m : ℝ)*(x.val i)^2) :=
      Finset.sum_congr rfl fun r _ => row r
    _ = _ := by
      simp
      ring

private theorem node_count {d m : ℕ} (hm : 0 < m) (w : Fin m → Fin (d+1)) (i : Fin (d+1)) :
    (node hm w).val i = count i w / (m : ℝ) := by
  exact node_coord hm w i

/-- The weighted empirical point has the original barycentric coordinate as its mean. -/
theorem first {d m : ℕ} (hm : 0 < m) (x : BarySimplex d) (i : Fin (d+1)) :
    (∑ w : Fin m → Fin (d+1), weight x w * (node hm w).val i) = x.val i := by
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    _ = (∑ w : Fin m → Fin (d+1), weight x w * count i w) / (m : ℝ) := by
      simp only [node_count, Finset.sum_div, mul_div_assoc]
    _ = _ := by rw [count_mean, mul_comm (m : ℝ), mul_div_cancel_right₀ _ pos.ne']

/-- The raw second moment includes the diagonal contribution from repeated positions. -/
theorem second {d m : ℕ} (hm : 0 < m) (x : BarySimplex d) (i : Fin (d+1)) :
    (∑ w : Fin m → Fin (d+1), weight x w * ((node hm w).val i)^2) =
      (x.val i)^2 + x.val i * (1 - x.val i) / (m : ℝ) := by
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    _ = (∑ w : Fin m → Fin (d+1), weight x w * (count i w)^2) / (m : ℝ)^2 := by
      simp only [node_count, div_pow, Finset.sum_div, mul_div_assoc]
    _ = _ := by
      rw [count_square]
      field_simp [pos.ne']; ring

/-- Exact centered variance of a single barycentric coordinate. -/
theorem variance {d m : ℕ} (hm : 0 < m) (x : BarySimplex d) (i : Fin (d+1)) :
    (∑ w : Fin m → Fin (d+1), weight x w * ((node hm w).val i - x.val i)^2) =
      x.val i * (1 - x.val i) / (m : ℝ) := by
  calc
    _ = ∑ w : Fin m → Fin (d+1),
        (weight x w * ((node hm w).val i)^2 - (weight x w * (node hm w).val i) * (2 * x.val i) +
          weight x w * (x.val i)^2) := Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, first hm x i, second hm x i, sum_weight (m := m) x]
      ring

/-- The total squared displacement is bounded independently of the number of vertices. -/
theorem total_variance {d m : ℕ} (hm : 0 < m) (x : BarySimplex d) :
    (∑ w : Fin m → Fin (d+1), weight x w * ∑ i, ((node hm w).val i - x.val i)^2) =
      (1 - ∑ i, (x.val i)^2) / (m : ℝ) := by
  have coordSum : (∑ i, x.val i * (1 - x.val i)) = 1 - ∑ i, (x.val i)^2 := by
    calc
      _ = ∑ i, (x.val i - (x.val i)^2) := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib, x.property.2]
  calc
    _ = ∑ w : Fin m → Fin (d+1), ∑ i, weight x w * ((node hm w).val i - x.val i)^2 := by
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ w : Fin m → Fin (d+1), weight x w * ((node hm w).val i - x.val i)^2 :=
      Finset.sum_comm
    _ = ∑ i, x.val i * (1 - x.val i) / (m : ℝ) :=
      Finset.sum_congr rfl fun i _ => variance hm x i
    _ = _ := by rw [← Finset.sum_div, coordSum]

end W863BernsteinMoments
