import W251Flags
import W251SlotProducts

/-! # Expected correction for the six-vertex integer flag score -/

open scoped BigOperators

noncomputable section

namespace W251ScoreExpectation

open W251Flags W251Sampling W251SlotProducts W251LocalEnergy

def sampleEdge {n : ℕ} (e : Fin n → Fin n → Fin n → ℕ) (s : Fin 6 → Fin n)
    (a b c : ℕ) : ℕ :=
  e (s ⟨a % 6, Nat.mod_lt _ (by decide)⟩) (s ⟨b % 6, Nat.mod_lt _ (by decide)⟩)
    (s ⟨c % 6, Nat.mod_lt _ (by decide)⟩)

def sampleScore {n : ℕ} (e : Fin n → Fin n → Fin n → ℕ) (s : Fin 6 → Fin n) : ℤ :=
  scoreOf (sampleEdge e s)

def sampleCorrection {n : ℕ} (e : Fin n → Fin n → Fin n → ℕ) (s : Fin 6 → Fin n) : ℤ :=
  correction (rootType (sampleEdge e s)) (extension (sampleEdge e s) 4) (extension (sampleEdge e s) 5)

def rootCode {V : Type*} (e : V → V → V → ℕ) (r : Fin 4 → V) : ℕ :=
  e (r 0) (r 1) (r 2) + 2*e (r 0) (r 1) (r 3) +
    4*e (r 0) (r 2) (r 3) + 8*e (r 1) (r 2) (r 3)

def extensionCode {V : Type*} (e : V → V → V → ℕ) (r : Fin 4 → V) (v : V) : ℕ :=
  e (r 0) (r 1) v + 2*e (r 0) (r 2) v + 4*e (r 0) (r 3) v +
    8*e (r 1) (r 2) v + 16*e (r 1) (r 3) v + 32*e (r 2) (r 3) v

def firstVector (x : First) : Fin 4 → ℝ := ![(x.x1 : ℝ), x.x2, x.x3, x.x4]
def secondVector (x : Second) : Fin 5 → ℝ := ![(x.g1 : ℝ), x.g2, x.g3, x.g4, x.g5]

theorem first_cross_cast (x y : First) :
    (firstCross x y : ℝ) = bilinear firstMatrix (firstVector x) (firstVector y) := by
  simp [firstCross, bilinear, firstMatrix, firstVector, Fin.sum_univ_succ]
  <;> ring

theorem second_cross_cast (x y : Second) :
    (secondCross x y : ℝ) = bilinear secondMatrix (secondVector x) (secondVector y) := by
  simp [secondCross, bilinear, secondMatrix, secondVector, Fin.sum_univ_succ]
  <;> ring

private theorem correction_other {r x y : ℕ} (h1 : r ≠ 1) (h3 : r ≠ 3) :
    correction r x y = 0 := by
  unfold correction
  split <;> simp_all

/-- Positivity at a fixed type, including the antisymmetric flag on type 3. -/
theorem conditional_correction_nonneg {V : Type*} [Fintype V] (r : ℕ) (d : V → ℕ) :
    0 ≤ mean (fun a : V => mean (fun b : V => (correction r (d a) (d b) : ℝ))) := by
  by_cases h1 : r = 1
  · subst r
    simp only [correction, Int.cast_mul, Int.cast_ofNat, first_cross_cast]
    simp_rw [mean_scale]
    have h := first_flag_product_nonneg (fun a => firstVector (first (d a)))
    linarith
  by_cases h3 : r = 3
  · subst r
    let z : V → ℝ := fun a => ((second (d a)).g0 : ℝ)
    let x : V → Fin 5 → ℝ := fun a => secondVector (second (d a))
    have hcross (a b : V) : (correction 3 (d a) (d b) : ℝ) =
        36 * (z a * z b) + 3 * bilinear secondMatrix (x a) (x b) := by
      simp only [correction, z, x, Int.cast_mul, Int.cast_add, Int.cast_ofNat, second_cross_cast]
      ring
    simp_rw [hcross, mean_add, mean_scale, mean_scale_right]
    have h := second_flag_product_nonneg x
    nlinarith only [h, sq_nonneg (mean z)]
  · have hzero (a b : V) : (correction r (d a) (d b) : ℝ) = 0 := by
      rw [correction_other h1 h3]
      norm_num
    simp_rw [hzero]
    simp [mean]

/-- The integer correction in the six-vertex certificate has nonnegative
expectation. No condition on repeated vertices or on the host is needed. -/
theorem correction_average_nonneg (n : ℕ) (e : Fin n → Fin n → Fin n → ℕ) :
    0 ≤ extensionAverage 6 n (fun s => (sampleCorrection e s : ℝ)) := by
  let g := fun (r : Fin 4 → Fin n) (a b : Fin n) =>
    (correction (rootCode e r) (extensionCode e r a) (extensionCode e r b) : ℝ)
  change 0 ≤ extensionAverage 6 n (fun s => g (root4 s) (s 4) (s 5))
  rw [four_root_average n g]
  apply W251SlotProducts.mean_nonneg
  intro r
  exact conditional_correction_nonneg (rootCode e r) (extensionCode e r)

/-- The normalization of the integer score is 72. -/
theorem score_average_eq (n : ℕ) (hn : 0 < n) (e : Fin n → Fin n → Fin n → ℕ) :
    extensionAverage 6 n (fun s => (sampleScore e s : ℝ)) =
      72 * mean (fun v =>
        (rootedEdgeMean (fun a b c => (e a b c : ℝ)) v - 4 / 9) *
        (1 - rootedEdgeMean (fun a b c => (e a b c : ℝ)) v)) -
      extensionAverage 6 n (fun s => (sampleCorrection e s : ℝ)) := by
  let w := fun s : Fin 6 → Fin n =>
    ((e (s 0) (s 1) (s 2) : ℝ) - 4 / 9) * (1 - (e (s 0) (s 3) (s 4) : ℝ))
  have hp : (fun s => (sampleScore e s : ℝ)) =
      (fun s => 72 * w s - (sampleCorrection e s : ℝ)) := by
    funext s
    change ((8 * (9 * (e (s 0) (s 1) (s 2) : ℤ) - 4) *
      (1 - (e (s 0) (s 3) (s 4) : ℤ)) - sampleCorrection e s : ℤ) : ℝ) = _
    push_cast
    dsimp [w]
    ring
  have ho := one_root_edge_product n hn (fun a b c => (e a b c : ℝ))
  rw [hp]
  simp only [extensionAverage_eq_mean] at ho ⊢
  rw [mean_sub, mean_scale]
  change mean w = _ at ho
  rw [ho]

end W251ScoreExpectation
