import Mathlib

/-! Directional rigidity from corner sums of a covered, square-free signing.
An off-diagonal corner sum is minus four times the number of alternating
squares for its direction pair. The remaining argument is on finite arrays. -/

open scoped BigOperators

namespace MathFleet.W58.CoveredRowStability

variable {I V : Type*} [Fintype I] [Fintype V]

/-- Cube notation: B is one quarter of the vertex count and k i is the
number of positive edges in row i minus B. -/
structure CornerArray (I V : Type*) [Fintype I] [Fintype V] where
  sign : I → V → ℤ
  sign_cases : ∀ i x, sign i x = 1 ∨ sign i x = -1
  B : ℤ
  k : I → ℤ
  vertices : (Fintype.card V : ℤ) = 4*B
  row_sum : ∀ i, (∑ x, sign i x) = 4*k i
  alt : I → I → ℤ
  alt_nonneg : ∀ i j, 0 ≤ alt i j
  alt_diag : ∀ i, alt i i = 0
  alt_symm : ∀ i j, alt i j = alt j i
  corner : ∀ i j, i ≠ j → (∑ x, sign i x * sign j x) = -4*alt i j

variable (C : CornerArray I V)

def degree (x : V) : ℤ := ∑ i, C.sign i x
def rowAlt (i : I) : ℤ := ∑ j, C.alt i j
/-- Every geometric alternating face is counted at each of its two axes. -/
def orderedAlt : ℤ := ∑ i, rowAlt C i
def deficit (t : ℤ) : ℤ := t*C.B - ∑ i, C.k i

private theorem rowAlt_nonneg (i : I) : 0 ≤ rowAlt C i :=
  Finset.sum_nonneg (fun j _ => C.alt_nonneg i j)

private theorem two_rowAlt_le (i : I) : 2*rowAlt C i ≤ orderedAlt C := by
  classical
  have heach (j : I) : C.alt i j ≤ rowAlt C j := by
    rw [C.alt_symm i j]
    exact Finset.single_le_sum (f := fun l => C.alt j l)
      (fun l _ => C.alt_nonneg j l) (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => heach j)
  have ha := Finset.sum_erase_add (s := Finset.univ) (fun j => C.alt i j) (Finset.mem_univ i)
  have hb := Finset.sum_erase_add (s := Finset.univ) (rowAlt C) (Finset.mem_univ i)
  change _ + _ = rowAlt C i at ha
  change _ + _ = orderedAlt C at hb
  linarith only [h, ha, hb, C.alt_diag i]

theorem row_degree (i : I) :
    (∑ x, C.sign i x * degree C x) = 4*C.B - 4*rowAlt C i := by
  classical
  calc
    _ = ∑ j, ∑ x, C.sign i x * C.sign j x := by
      simp only [degree, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ j : I, ((if j = i then (Fintype.card V : ℤ) else 0) - 4*C.alt i j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        have hs (x : V) : C.sign i x * C.sign i x = 1 := by
          rcases C.sign_cases i x with h | h <;> simp [h]
        simp [hs, C.alt_diag]
      · simpa [hj] using C.corner i j (Ne.symm hj)
    _ = _ := by
      simp [rowAlt, Finset.sum_sub_distrib, Finset.mul_sum, C.vertices]

private theorem first_moment :
    (∑ x, degree C x) = 4 * ∑ i, C.k i := by
  unfold degree
  rw [Finset.sum_comm]
  simp only [C.row_sum, Finset.mul_sum]

private theorem second_moment :
    (∑ x, (degree C x)^2) = (Fintype.card I : ℤ)*(4*C.B) - 4*orderedAlt C := by
  calc
    _ = ∑ x, ∑ i, C.sign i x * degree C x := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [degree, pow_two, Finset.sum_mul]
    _ = ∑ i, ∑ x, C.sign i x * degree C x := Finset.sum_comm
    _ = _ := by
      simp only [row_degree, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, orderedAlt, Finset.mul_sum]

/-- Exact centered second moment. Its last term is eight times the
number of geometric alternating squares, with a negative sign. -/
theorem squared_residual (t : ℤ) (hn : (Fintype.card I : ℤ) = t^2) :
    (∑ x, (degree C x-t)^2) = 8*t*deficit C t - 4*orderedAlt C := by
  calc
    _ = ∑ x, ((degree C x)^2 - (2*t)*degree C x + t^2) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        first_moment, second_moment]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C.vertices, hn, deficit]
      ring

private theorem residual_even (t : ℤ) (hn : (Fintype.card I : ℤ) = t^2) (x : V) :
    ∃ z : ℤ, degree C x - t = 2*z := by
  classical
  let u (i : I) : ℤ := if C.sign i x = 1 then 0 else -1
  have hu (i : I) : C.sign i x = 1 + 2*u i := by
    rcases C.sign_cases i x with h | h <;> norm_num [u, h]
  have hd : degree C x = (Fintype.card I : ℤ) + 2*∑ i, u i := by
    calc
      _ = ∑ i, (1 + 2*u i) := Finset.sum_congr rfl (fun i _ => hu i)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  obtain ⟨w, hw⟩ : ∃ w : ℤ, t^2 - t = 2*w := by
    let d := t / 2
    by_cases h : t%2 = 0
    · have he : t = 2*d := by dsimp [d]; omega
      refine ⟨2*d^2-d, ?_⟩
      rw [he]
      ring
    · have he : t = 2*d+1 := by dsimp [d]; omega
      refine ⟨2*d^2+d, ?_⟩
      rw [he]
      ring
  exact ⟨w + ∑ i, u i, by rw [hd, hn]; linarith only [hw]⟩

private theorem int_le_square (z : ℤ) : z ≤ z^2 := by
  by_cases hz : z ≤ 0
  · exact hz.trans (sq_nonneg z)
  · have h := mul_nonneg (by omega : 0 ≤ z) (by omega : 0 ≤ z-1)
    nlinarith only [h]

/-- In a square dimension, losing delta edges from the covered bound
costs at most delta edges in either direction in any individual row.
The conclusion is multiplied by t to keep it integral. -/
theorem row_stability (t : ℤ) (hn : (Fintype.card I : ℤ) = t^2) (i : I) :
    |t*C.k i-C.B| ≤ t*deficit C t := by
  have hrow : (∑ x, C.sign i x*(degree C x-t)) = 4*(C.B-rowAlt C i-t*C.k i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, C.row_sum, row_degree]
    ring
  have hp (x : V) :
      2*(C.sign i x*(degree C x-t)) ≤ (degree C x-t)^2 ∧
      -(2*(C.sign i x*(degree C x-t))) ≤ (degree C x-t)^2 := by
    obtain ⟨z, hz⟩ := residual_even C t hn x
    rw [hz]
    rcases C.sign_cases i x with h | h <;> rw [h] <;> constructor <;>
      nlinarith only [int_le_square z, int_le_square (-z)]
  have pos := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (hp x).1)
  have neg := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (hp x).2)
  rw [← Finset.mul_sum, hrow, squared_residual C t hn] at pos
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hrow, squared_residual C t hn] at neg
  apply abs_le.mpr
  constructor <;> linarith only [pos, neg, two_rowAlt_le C i, rowAlt_nonneg C i]

theorem positive_deficit_of_not_dvd (t : ℤ) (ht : 0 < t)
    (hn : (Fintype.card I : ℤ) = t^2) (i : I) (hdiv : ¬ t ∣ C.B) :
    0 < deficit C t := by
  by_contra! h
  have hb := row_stability C t hn i
  have hnon : t*deficit C t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le h
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  exact hdiv ⟨C.k i, by linarith only [hl, hu, hnon]⟩

#print axioms row_degree
#print axioms squared_residual
#print axioms row_stability
#print axioms positive_deficit_of_not_dvd

end MathFleet.W58.CoveredRowStability
