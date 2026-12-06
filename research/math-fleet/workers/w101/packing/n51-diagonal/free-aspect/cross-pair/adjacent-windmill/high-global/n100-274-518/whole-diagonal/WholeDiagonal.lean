import OMAStatements.S_mo_314229

namespace W101.WholeDiagonal

open OMA.S_mo_314229
open scoped BigOperators

variable {R : Type*} [CommRing R]

private def contribution (z : R) (start width p : ℕ) : R :=
  if start ≤ p ∧ p < start+width then z^p else 0

private theorem geometric (z : R) (n : ℕ) :
    (1-z) * (∑ i ∈ Finset.range n, z^i) = 1-z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem segment (z : R) (s a w : ℕ) (fit : a+w ≤ s) :
    (1-z) * (∑ p ∈ Finset.range s, contribution z a w p) = z^a * (1-z^w) := by
  induction w with
  | zero => simp [contribution]
  | succ w ih =>
    have last : a+w ∈ Finset.range s := Finset.mem_range.mpr (by omega)
    have split (p : ℕ) : contribution z a (w+1) p =
        contribution z a w p + (if a+w = p then z^p else 0) := by
      by_cases e : a+w = p
      · subst p
        simp [contribution]
      · have eqv : (a ≤ p ∧ p < a+(w+1)) ↔ (a ≤ p ∧ p < a+w) := by omega
        simp [contribution, eqv, e]
    simp_rw [split]
    rw [Finset.sum_add_distrib, mul_add, ih (by omega)]
    simp only [Finset.sum_ite_eq, last, if_true, pow_add, pow_succ]
    ring

private theorem rectangleSum (s : ℕ) (f g : ℕ → R) :
    (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, f i * g j) =
    (∑ i ∈ Finset.range s, f i) * (∑ j ∈ Finset.range s, g j) := by
  simp only [Finset.sum_mul, Finset.mul_sum]

/-- Every placement realizing the registered predicate supplies an exact
diagonal generating identity over any commutative ring. -/
theorem tiles_projection (A : Finset ℕ) (tiled : Tiles A) :
    ∃ s : ℕ, 0 < s ∧ ∃ t : ℕ → ℕ, ∀ z : R,
      (∑ k ∈ A, z^(t k) * (1-z^k) * (1-z^(k+1))) = (1-z^s)^2 := by
  classical
  obtain ⟨s, hs, x, y, r, fits, covers⟩ := tiled
  refine ⟨s, hs, fun k => x k + y k, ?_⟩
  intro z
  let X := fun k i => contribution z (x k) (wd k (r k)) i
  let Y := fun k j => contribution z (y k) (ht k (r k)) j
  have cell (i : ℕ) (hi : i ∈ Finset.range s) (j : ℕ) (hj : j ∈ Finset.range s) :
      (∑ k ∈ A, X k i * Y k j) = z^i*z^j := by
    obtain ⟨k, hk, unique⟩ := covers i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    rw [Finset.sum_eq_single k]
    · simp [X, Y, contribution, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2]
    · intro l hl ne
      by_cases hx : x l ≤ i ∧ i < x l + wd l (r l)
      · by_cases hy : y l ≤ j ∧ j < y l + ht l (r l)
        · exact (ne (unique l ⟨hl, hx.1, hx.2, hy.1, hy.2⟩)).elim
        · simp [Y, contribution, hy]
      · simp [X, contribution, hx]
    · exact fun notMem => (notMem hk.1).elim
  have partition :
      (∑ k ∈ A, ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, X k i * Y k j) =
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, z^i*z^j) := by
    calc
      _ = ∑ i ∈ Finset.range s, ∑ k ∈ A, ∑ j ∈ Finset.range s, X k i * Y k j := Finset.sum_comm
      _ = ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, ∑ k ∈ A, X k i * Y k j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        exact cell i hi
  have tile (k : ℕ) (hk : k ∈ A) :
      (1-z)^2 * (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, X k i * Y k j) =
      z^(x k+y k) * (1-z^k) * (1-z^(k+1)) := by
    rw [rectangleSum]
    calc
      _ = ((1-z)*(∑ i ∈ Finset.range s, X k i)) *
          ((1-z)*(∑ j ∈ Finset.range s, Y k j)) := by ring
      _ = _ := by
        dsimp only [X, Y]
        rw [segment z s (x k) (wd k (r k)) (fits k hk).1,
            segment z s (y k) (ht k (r k)) (fits k hk).2]
        cases hr : r k <;> simp [wd, ht, hr, pow_add] <;> ring
  calc
    _ = ∑ k ∈ A, (1-z)^2 * (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, X k i * Y k j) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (tile k hk).symm
    _ = (1-z)^2 * (∑ k ∈ A, ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, X k i * Y k j) :=
      (Finset.mul_sum ..).symm
    _ = (1-z)^2 * (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, z^i*z^j) := by rw [partition]
    _ = ((1-z)*(∑ i ∈ Finset.range s, z^i))^2 := by
      rw [rectangleSum]
      ring
    _ = _ := by rw [geometric]

#print axioms tiles_projection

end W101.WholeDiagonal
