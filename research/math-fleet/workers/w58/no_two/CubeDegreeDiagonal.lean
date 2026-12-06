import EmptyCubeOperators
import HarmonicDegree

/-! Signed adjacency on an arbitrary square-free Boolean cube. The two paths
across a square contribute a coefficient of absolute value two exactly on
the empty and two-edge faces. This gives a reciprocal-weighted bound for
the signed adjacency of every real vertex function. -/

open Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section

namespace MathFleet.W58.CubeDegreeDiagonal

open NoTwoDegree
open SaturatedEmptyLink (Cube)
open EmptyCubeOperators
open HarmonicDegree

/-- The coefficient of the unit mass at the first vertex, evaluated at the second. -/
def point {n : ℕ} (p x : Cube n) : ℝ := if p = x then 1 else 0

def entry {n : ℕ} (H : SimpleGraph (Cube n)) (x y : Cube n) : ℝ :=
  signedOp H (point y) x

theorem forward_entry {n : ℕ} (H : SimpleGraph (Cube n)) (u : Vector n) (x : Cube n) :
    forward (entry H) u x = signedOp H u x := by
  unfold forward entry signedOp
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [point, mul_ite, ite_mul]

private theorem dot_point {n : ℕ} (u : Vector n) (x : Cube n) :
    u ⬝ᵥ point x = u x := by
  simp [dotProduct, point, mul_ite]

private theorem point_dot {n : ℕ} (x : Cube n) (u : Vector n) :
    point x ⬝ᵥ u = u x := by
  simp [dotProduct, point, ite_mul]

theorem entry_symmetric {n : ℕ} (H : SimpleGraph (Cube n)) (x y : Cube n) :
    entry H x y = entry H y x := by
  have h := signed_adjoint H (point y) (point x)
  rw [dot_point, point_dot] at h
  exact h

theorem gram_entry {n : ℕ} (H : SimpleGraph (Cube n)) (x y : Cube n) :
    gram (entry H) x y = signedOp H (signedOp H (point y)) x := by
  have hrow : (fun z => entry H y z) = signedOp H (point y) :=
    funext (fun z => entry_symmetric H y z)
  change forward (entry H) (fun z => entry H y z) x = _
  rw [forward_entry, hrow]

def coefficient {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i j : Fin n) : ℝ :=
  if i < j then sign H x i * sign H (flip x i) j + sign H x j * sign H (flip x j) i else 0

/-- The empty and two-edge directions contribute two units apiece. -/
def faceWeight {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i j : Fin n) : ℝ :=
  if i < j ∧ (face H x i j = 0 ∨ face H x i j = 2) then 2 else 0

def diagonalWeight {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) : ℝ :=
  (n : ℝ) + ∑ i, ∑ j, faceWeight H x i j

private theorem abs_paths (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (hs : a+b+c+d ≤ 3) :
    abs ((2*(a:ℝ)-1)*(2*(c:ℝ)-1)+(2*(b:ℝ)-1)*(2*(d:ℝ)-1)) =
    (if a+b+c+d=0 ∨ a+b+c+d=2 then 2 else 0) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num at *

theorem abs_coefficient {n : ℕ} (H : SimpleGraph (Cube n))
    (hfree : ¬ cycleGraph 4 ⊑ H) (x : Cube n) (i j : Fin n) :
    |coefficient H x i j| = faceWeight H x i j := by
  by_cases h : i < j
  · have hf := face_le_three H hfree x (ne_of_lt h)
    simpa only [coefficient, faceWeight, h, if_true, true_and, sign, face] using
      (abs_paths _ _ _ _ (edge_le_one H x i) (edge_le_one H x j)
        (edge_le_one H (flip x i) j) (edge_le_one H (flip x j) i) hf)
  · simp [coefficient, faceWeight, h]

theorem two_steps {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (u : Vector n) :
    signedOp H (signedOp H u) x = (n : ℝ)*u x +
      ∑ i, ∑ j, coefficient H x i j * u (flip (flip x i) j) := by
  let f (i j : Fin n) := sign H x i * (sign H (flip x i) j * u (flip (flip x i) j))
  have hdiag (i : Fin n) : f i i = u x := by
    simp only [f, sign_flip, flip_twice, ← mul_assoc, sign_mul_self, one_mul]
  have hp (i j : Fin n) : (if i < j then f i j + f j i else 0) =
      coefficient H x i j * u (flip (flip x i) j) := by
    by_cases h : i < j
    · simp only [coefficient, h, if_true, f, flip_swap x (ne_of_lt h).symm]
      ring
    · simp [coefficient, h]
  calc
    _ = ∑ i, ∑ j, f i j := by simp only [signedOp, f, Finset.mul_sum]
    _ = _ := by
      rw [pair_axes]
      simp only [hdiag, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

private theorem abs_add_rows {X : Type*} [Fintype X] (f g : X → ℝ) :
    (∑ x, |f x + g x|) ≤ (∑ x, |f x|) + ∑ x, |g x| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => abs_add_le _ _)

private theorem abs_sum_rows {I X : Type*} [Fintype I] [Fintype X] (f : I → X → ℝ) :
    (∑ x, |∑ i, f i x|) ≤ ∑ i, ∑ x, |f i x| := by
  calc
    _ ≤ ∑ x, ∑ i, |f i x| :=
      Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs (fun i => f i x) univ)
    _ = _ := Finset.sum_comm

private theorem sum_abs_point {n : ℕ} (x : Cube n) (c : ℝ) :
    (∑ y : Cube n, |c * point y x|) = |c| := by
  rw [Finset.sum_eq_single x]
  · simp [point]
  · intro y _ hy
    simp [point, hy]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- Summing absolute Gram entries counts one diagonal term per direction
and at most two units for each incident empty or two-edge square. -/
theorem gram_row_le {n : ℕ} (H : SimpleGraph (Cube n)) (hfree : ¬ cycleGraph 4 ⊑ H)
    (x : Cube n) : (∑ y, |gram (entry H) x y|) ≤ diagonalWeight H x := by
  let F (i j : Fin n) (y : Cube n) := coefficient H x i j * point y (flip (flip x i) j)
  have hrest : (∑ y, |∑ i, ∑ j, F i j y|) ≤ ∑ i, ∑ j, |coefficient H x i j| := by
    calc
      _ ≤ ∑ i, ∑ y, |∑ j, F i j y| := abs_sum_rows (fun i y => ∑ j, F i j y)
      _ ≤ ∑ i, ∑ j, ∑ y, |F i j y| :=
        Finset.sum_le_sum (fun i _ => abs_sum_rows (F i))
      _ = _ := by simp only [F, sum_abs_point]
  calc
    _ = ∑ y, |(n:ℝ)*point y x + ∑ i, ∑ j, F i j y| := by
      apply Finset.sum_congr rfl
      intro y _
      rw [gram_entry, two_steps]
    _ ≤ (∑ y, |(n:ℝ)*point y x|) + ∑ y, |∑ i, ∑ j, F i j y| :=
      abs_add_rows _ _
    _ ≤ (∑ y, |(n:ℝ)*point y x|) + ∑ i, ∑ j, |coefficient H x i j| :=
      add_le_add le_rfl hrest
    _ = _ := by
      simp only [sum_abs_point, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        abs_coefficient H hfree, diagonalWeight]

/-- Every source vector satisfies the reciprocal-weighted inequality
on the canonical cube, with no restriction on the number of two-edge faces. -/
theorem signed_cube_harmonic {n : ℕ} (H : SimpleGraph (Cube n))
    (hfree : ¬ cycleGraph 4 ⊑ H) (u : Vector n) :
    (∑ x, (signedOp H u x)^2 / diagonalWeight H x) ≤ ∑ y, (u y)^2 := by
  have hen (g : Vector n) : (∑ y, (backward (entry H) g y)^2) ≤
      ∑ x, diagonalWeight H x * (g x)^2 := by
    apply (gram_envelope (entry H) g).trans
    exact Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_right (gram_row_le H hfree x) (sq_nonneg (g x)))
  simpa only [forward_entry] using harmonic_test (entry H) (diagonalWeight H) hen u

/-- Number of incident empty or two-edge faces, counting each unordered
coordinate pair once. -/
def evenFaceCount {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ (face H x i j = 0 ∨ face H x i j = 2) then 1 else 0

theorem weight_eq_count {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) :
    diagonalWeight H x = (n : ℝ) + 2 * (evenFaceCount H x : ℝ) := by
  unfold diagonalWeight evenFaceCount
  simp only [Nat.cast_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j ∧ (face H x i j = 0 ∨ face H x i j = 2) <;> simp [faceWeight,h]

private theorem signed_ones {n : ℕ} (H : SimpleGraph (Cube n)) (hH : H ≤ hypercube n)
    (x : Cube n) : signedOp H (fun _ => 1) x = 2*(H.degree x : ℝ) - n := by
  have hs : (∑ i : Fin n, (edge H x i : ℝ)) = (H.degree x : ℝ) := by
    exact_mod_cast edge_sum H hH x
  calc
    _ = 2 * (∑ i : Fin n, (edge H x i : ℝ)) - ∑ _i : Fin n, (1 : ℝ) := by
      simp only [signedOp, sign, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by simp [hs]

/-- Any predicate reversing across every host edge selects one parity shore.
The harmonic degree sum on that shore is at most the size of its complement. -/
theorem harmonic_on_shore {n : ℕ} (H : SimpleGraph (Cube n)) (hH : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) (P : Cube n → Prop)
    (hflip : ∀ (x : Cube n) (i : Fin n), P (flip x i) ↔ ¬ P x) :
    (∑ x ∈ Finset.univ.filter P,
      (2*(H.degree x : ℝ)-n)^2 / ((n : ℝ)+2*(evenFaceCount H x : ℝ))) ≤
        ((Finset.univ.filter (fun x : Cube n => ¬P x)).card : ℝ) := by
  let u : Vector n := fun y => if P y then 0 else 1
  have hu (x : Cube n) : signedOp H u x = if P x then 2*(H.degree x : ℝ)-n else 0 := by
    by_cases hx : P x
    · rw [if_pos hx, ← signed_ones H hH x]
      unfold signedOp
      apply Finset.sum_congr rfl
      intro i _
      have hf : ¬P (flip x i) := fun h => (hflip x i).mp h hx
      simp [u,hf]
    · rw [if_neg hx]
      unfold signedOp
      apply Finset.sum_eq_zero
      intro i _
      have hf : P (flip x i) := (hflip x i).mpr hx
      simp [u,hf]
  calc
    _ = ∑ x, (signedOp H u x)^2 / diagonalWeight H x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : P x <;> simp [hu, hx, weight_eq_count]
    _ ≤ ∑ y, (u y)^2 := signed_cube_harmonic H hfree u
    _ = _ := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : P y <;> simp [u,hy]

#print axioms harmonic_on_shore
#print axioms abs_coefficient
#print axioms two_steps
#print axioms gram_row_le
#print axioms signed_cube_harmonic

end MathFleet.W58.CubeDegreeDiagonal
