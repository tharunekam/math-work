import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Row incidence with a nonzero pivot coordinate

Over a fixed vector with nonzero coordinate `j`, a row annihilating that vector
is parametrized by its other coordinates divided by the pivot. The forward
parametrization uses only sums and products, so it is smooth even at parameters
where the pivot coordinate vanishes.
-/

namespace W863IncidenceRows

open scoped BigOperators ContDiff

abbrev Rows (R : Type*) (n : ℕ) := R → Fin (n + 1) → ℂ
abbrev FreeRows (R : Type*) (n : ℕ) := R → Fin n → ℂ

/-- Insert the pivot entry needed to annihilate `v`; scale all remaining entries
by the pivot coordinate. -/
noncomputable def row {n : ℕ} (j : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (b : Fin n → ℂ) :
    Fin (n + 1) → ℂ :=
  j.insertNth (-(∑ h, b h * v (j.succAbove h))) (fun h => v j * b h)

theorem row_pivot {n : ℕ} (j : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (b : Fin n → ℂ) :
    row j v b j = -(∑ h, b h * v (j.succAbove h)) :=
  Fin.insertNth_apply_same _ _ _

theorem row_other {n : ℕ} (j : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (b : Fin n → ℂ)
    (h : Fin n) : row j v b (j.succAbove h) = v j * b h :=
  Fin.insertNth_apply_succAbove _ _ _ _

theorem row_annihilates {n : ℕ} (j : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (b : Fin n → ℂ) :
    (∑ i, row j v b i * v i) = 0 := by
  rw [Fin.sum_univ_succAbove (fun i => row j v b i * v i) j, row_pivot]
  have tail : (∑ h, row j v b (j.succAbove h) * v (j.succAbove h)) =
      v j * (∑ h, b h * v (j.succAbove h)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => (congrArg (fun x => x * v (j.succAbove h))
      (row_other j v b h)).trans (mul_assoc _ _ _)
  rw [tail]
  ring

/-- The inverse coordinates away from the pivot recover any annihilating row. -/
theorem row_of_annihilates {n : ℕ} (j : Fin (n + 1)) (v a : Fin (n + 1) → ℂ)
    (hj : v j ≠ 0) (ha : (∑ i, a i * v i) = 0) :
    row j v (fun h => a (j.succAbove h) / v j) = a := by
  let b : Fin n → ℂ := fun h => a (j.succAbove h) / v j
  have off (h : Fin n) : row j v b (j.succAbove h) = a (j.succAbove h) := by
    rw [row_other]
    change v j * (a (j.succAbove h) / v j) = a (j.succAbove h)
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ hj)
  have equalSums := (row_annihilates j v b).trans ha.symm
  rw [Fin.sum_univ_succAbove (fun i => row j v b i * v i) j,
      Fin.sum_univ_succAbove (fun i => a i * v i) j] at equalSums
  simp only [off] at equalSums
  have pivot : row j v b j = a j := mul_right_cancel₀ hj (add_right_cancel equalSums)
  funext i
  by_cases hi : i = j
  · subst i
    exact pivot
  · obtain ⟨h, rfl⟩ := Fin.exists_succAbove_eq hi
    exact off h

/-- The parameter map for the entire row family. -/
noncomputable def parametrize {U R : Type*} {n : ℕ} (j : Fin (n + 1))
    (v : U → Fin (n + 1) → ℂ) (p : U × FreeRows R n) : Rows R n :=
  fun r => row j (v p.1) (p.2 r)

theorem annihilates_parametrize {U R : Type*} {n : ℕ} (j : Fin (n + 1))
    (v : U → Fin (n + 1) → ℂ) (p : U × FreeRows R n) (r : R) :
    (∑ i, parametrize j v p r i * v p.1 i) = 0 :=
  row_annihilates j (v p.1) (p.2 r)

theorem factor_at {U R : Type*} {n : ℕ} (j : Fin (n + 1)) (v : U → Fin (n + 1) → ℂ)
    (u : U) (A : Rows R n) (hj : v u j ≠ 0) (hA : ∀ r, (∑ i, A r i * v u i) = 0) :
    ∃ b : FreeRows R n, parametrize j v (u, b) = A :=
  ⟨fun r h => A r (j.succAbove h) / v u j, funext fun r => row_of_annihilates j (v u) (A r) hj (hA r)⟩

/-- Real smoothness in the point parameter and all free row entries. -/
theorem contDiff_parametrize {U R : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Fintype R] {n : ℕ} {m : ℕ∞ω} (j : Fin (n + 1)) (v : U → Fin (n + 1) → ℂ)
    (hv : ContDiff ℝ m v) :
    ContDiff ℝ m (parametrize (R := R) j v) := by
  have point (i : Fin (n + 1)) :
      ContDiff ℝ m (fun p : U × FreeRows R n => v p.1 i) :=
    (contDiff_pi.mp hv i).comp contDiff_fst
  have free (r : R) (h : Fin n) :
      ContDiff ℝ m (fun p : U × FreeRows R n => p.2 r h) :=
    (contDiff_apply_apply ℝ ℂ r h).comp contDiff_snd
  apply contDiff_pi.mpr
  intro r
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = j
  · subst i
    have total : ContDiff ℝ m (fun p : U × FreeRows R n => ∑ h, p.2 r h * v p.1 (j.succAbove h)) :=
      ContDiff.sum fun h _ => (free r h).mul (point (j.succAbove h))
    simpa only [parametrize, row_pivot] using total.neg
  · obtain ⟨h, rfl⟩ := Fin.exists_succAbove_eq hi
    simpa only [parametrize, row_other] using (point j).mul (free r h)

/-- Additional unconstrained coordinates pass unchanged through the incidence chart. -/
noncomputable def withFree {U R F : Type*} {n : ℕ} (j : Fin (n + 1))
    (v : U → Fin (n + 1) → ℂ) (p : (U × FreeRows R n) × F) : Rows R n × F :=
  (parametrize j v p.1, p.2)

theorem contDiff_withFree {U R F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype R] {n : ℕ} {m : ℕ∞ω}
    (j : Fin (n + 1)) (v : U → Fin (n + 1) → ℂ) (hv : ContDiff ℝ m v) :
    ContDiff ℝ m (withFree (R := R) (F := F) j v) :=
  ((contDiff_parametrize j v hv).comp contDiff_fst).prodMk contDiff_snd

theorem factor_withFree {U R F : Type*} {n : ℕ} (j : Fin (n + 1))
    (v : U → Fin (n + 1) → ℂ) (u : U) (A : Rows R n) (y : F)
    (hj : v u j ≠ 0) (hA : ∀ r, (∑ i, A r i * v u i) = 0) :
    ∃ b : FreeRows R n, withFree j v ((u, b), y) = (A, y) := by
  obtain ⟨b, hb⟩ := factor_at j v u A hj hA
  exact ⟨b, congrArg (fun T => (T, y)) hb⟩

/-- Free parameters for a square block with its first `r` rows constrained. -/
abbrev Block (r n : ℕ) := FreeRows (Fin r) n × Rows (Fin (n + 1 - r)) n

/-- Put constrained rows first and fill all trailing rows independently. -/
def packRows {n r : ℕ} (a : Rows (Fin r) n) (b : Rows (Fin (n + 1 - r)) n) :
    Rows (Fin (n + 1)) n := fun i =>
  if hi : i.val < r then a ⟨i.val, hi⟩
  else b ⟨i.val - r, by have bound := i.isLt; omega⟩

theorem contDiff_packRows (n r : ℕ) {m : ℕ∞ω} :
    ContDiff ℝ m (fun p : Rows (Fin r) n × Rows (Fin (n + 1 - r)) n => packRows p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i.val < r
  · let a : Fin r := ⟨i.val, hi⟩
    have smooth : ContDiff ℝ m (fun p : Rows (Fin r) n × Rows (Fin (n + 1 - r)) n => p.1 a) :=
      (contDiff_apply ℝ (Fin (n + 1) → ℂ) a).comp contDiff_fst
    simpa only [packRows, dif_pos hi] using smooth
  · let b : Fin (n + 1 - r) := ⟨i.val - r, by have bound := i.isLt; omega⟩
    have smooth : ContDiff ℝ m (fun p : Rows (Fin r) n × Rows (Fin (n + 1 - r)) n => p.2 b) :=
      (contDiff_apply ℝ (Fin (n + 1) → ℂ) b).comp contDiff_snd
    simpa only [packRows, dif_neg hi] using smooth

/-- Square matrix chart, retaining completely arbitrary rows after the first `r`. -/
noncomputable def squareBlock {U : Type*} {n : ℕ} (r : ℕ) (j : Fin (n + 1))
    (v : U → Fin (n + 1) → ℂ) (p : U × Block r n) : Rows (Fin (n + 1)) n :=
  packRows (parametrize j v (p.1, p.2.1)) p.2.2

theorem contDiff_squareBlock {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {m : ℕ∞ω} (r : ℕ) (j : Fin (n + 1)) (v : U → Fin (n + 1) → ℂ)
    (hv : ContDiff ℝ m v) : ContDiff ℝ m (squareBlock r j v) := by
  have head : ContDiff ℝ m (fun p : U × Block r n => (p.1, p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have tail : ContDiff ℝ m (fun p : U × Block r n => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  exact (contDiff_packRows n r).comp (((contDiff_parametrize j v hv).comp head).prodMk tail)

/-- A given square matrix is in the chart as soon as its first `r` rows kill
the vector. No assumption is imposed on the remaining rows. -/
theorem factor_squareBlock {U : Type*} {n r : ℕ} (hr : r ≤ n + 1) (j : Fin (n + 1))
    (v : U → Fin (n + 1) → ℂ) (u : U) (A : Rows (Fin (n + 1)) n) (hj : v u j ≠ 0)
    (hA : ∀ a : Fin r, (∑ i, A (a.castLE hr) i * v u i) = 0) :
    ∃ b : Block r n, squareBlock r j v (u, b) = A := by
  obtain ⟨b, hb⟩ := factor_at j v u (fun a : Fin r => A (a.castLE hr)) hj hA
  let tail : Rows (Fin (n + 1 - r)) n := fun d => A ⟨r + d.val, by have bound := d.isLt; omega⟩
  refine ⟨(b, tail), ?_⟩
  change packRows (parametrize j v (u, b)) tail = A
  rw [hb]
  funext i
  by_cases hi : i.val < r
  · simpa only [packRows, dif_pos hi] using congrArg A
      (show (⟨i.val, hi⟩ : Fin r).castLE hr = i from Fin.ext rfl)
  · simp only [packRows, dif_neg hi, tail]
    apply congrArg A
    apply Fin.ext
    change r + (i.val - r) = i.val
    omega

end W863IncidenceRows
