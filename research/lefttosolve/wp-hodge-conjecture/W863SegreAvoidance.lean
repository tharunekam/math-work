import W863SegreEquations
import Mathlib.Data.Finset.Max

/-! An explicit family of s+t+1 linear forms detects each nonzero Segre tensor
if s+1 forms and t+1 forms detect its respective factors. The coefficient of
the product of the two first nonzero evaluations cannot cancel. -/

namespace W863SegreAvoidance

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863SegreCalculus W863SegreProduct
open scoped BigOperators

noncomputable def dot {n : ℕ} (l z : Coordinates n) : ℂ := ∑ i, l i * z i

theorem dot_eq_sum {n : ℕ} (l z : Coordinates n) : dot l z = ∑ i, l i * z i := rfl

theorem dot_tensor {a b : ℕ} (l z : Coordinates a) (m w : Coordinates b) :
    dot (tensor l m) (tensor z w) = dot l z * dot m w := by
  calc
    _ = ∑ p : Fin (a + 1) × Fin (b + 1), (l p.1 * m p.2) * (z p.1 * w p.2) :=
      (index a b).symm.sum_comp _
    _ = _ := by
      rw [Fintype.sum_prod_type, dot_eq_sum, dot_eq_sum, Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem dot_sum {n : ℕ} {ι : Type*} (S : Finset ι) (L : ι → Coordinates n) (z : Coordinates n) :
    dot (∑ p ∈ S, L p) z = ∑ p ∈ S, dot (L p) z := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem dot_scaled {n : ℕ} (l u v : Coordinates n) (α : ℂ)
    (h : ∀ i, u i = α * v i) : dot l u = α * dot l v := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (fun x => l i * x) (h i)).trans (mul_left_comm _ _ _)

theorem exists_first {n : ℕ} (x : Coordinates n) (hn : ∃ i, x i ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ h, h < i → x h = 0 := by
  classical
  let S := Finset.univ.filter (fun i => x i ≠ 0)
  obtain ⟨j, hj⟩ := hn
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2, ?_⟩
  intro h hh
  by_contra hz
  exact (not_le_of_gt hh) (S.min'_le h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))

noncomputable def mixedRow {a b s t : ℕ} (L : Fin (s + 1) → Coordinates a)
    (R : Fin (t + 1) → Coordinates b) (d : ℕ) : Coordinates (dim a b) :=
  ∑ p ∈ (Finset.univ.filter fun p : Fin (s + 1) × Fin (t + 1) => p.1.val + p.2.val = d),
    tensor (L p.1) (R p.2)

/-- All terms except the pivot pair vanish in the lowest possibly nonzero convolution row. -/
theorem lowest_row {a b s t : ℕ} (L : Fin (s + 1) → Coordinates a)
    (R : Fin (t + 1) → Coordinates b) (z : Coordinates a) (w : Coordinates b)
    (i : Fin (s + 1)) (j : Fin (t + 1))
    (hi : ∀ h, h < i → dot (L h) z = 0) (hj : ∀ h, h < j → dot (R h) w = 0) :
    dot (mixedRow L R (i.val + j.val)) (tensor z w) = dot (L i) z * dot (R j) w := by
  classical
  rw [mixedRow, dot_sum]
  simp_rw [dot_tensor]
  apply Finset.sum_eq_single (i, j)
  · rintro ⟨p, q⟩ hp hne
    have he := (Finset.mem_filter.mp hp).2
    change p.val + q.val = i.val + j.val at he
    by_cases hpi : p < i
    · rw [hi p hpi, zero_mul]
    · have hqj : q < j := by
        by_contra hq
        have ep : p = i := Fin.ext (by omega)
        have eq : q = j := Fin.ext (by omega)
        exact hne (Prod.ext ep eq)
      rw [hj q hqj, mul_zero]
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

/-- The pulled back detection rows, convolved to s+t+1 rows, witness the registered
hyperplane avoidance for the Segre image. Algebraicity of the image is supplied
separately, so this works for any factors for which it has been proved. -/
theorem small_image {a b s t : ℕ} {X : Set (HSpace a)} {Y : Set (HSpace b)}
    (hX : SmallSupport a s X) (hY : SmallSupport b t Y)
    (hAlg : ProjAlg (dim a b) (image X Y)) :
    SmallSupport (dim a b) (s + t) (image X Y) := by
  obtain ⟨LX, hLX⟩ := hX.2
  obtain ⟨LY, hLY⟩ := hY.2
  refine ⟨hAlg, fun d => mixedRow LX LY d.val, ?_⟩
  intro u hu huI
  obtain ⟨x, hx, y, hy, he⟩ := huI
  obtain ⟨_, _, EX⟩ := hX.1
  obtain ⟨_, _, EY⟩ := hY.1
  obtain ⟨z, hz, hzx, _⟩ := (EX x).mp hx
  obtain ⟨w, hw, hwy, _⟩ := (EY y).mp hy
  subst x
  subst y
  have hproj : projPt u = projPt (tensor z w) := he.symm.trans (projPt_tensor z w).symm
  obtain ⟨α, hα, hscale⟩ := (projPt_eq_iff hu (tensor_ne_zero hz hw)).mp hproj
  obtain ⟨i, hi, hi₀⟩ := exists_first (fun k => dot (LX k) z) (hLX z hz hx)
  obtain ⟨j, hj, hj₀⟩ := exists_first (fun k => dot (LY k) w) (hLY w hw hy)
  refine ⟨⟨i.val + j.val, by have h₁ := i.isLt; have h₂ := j.isLt; omega⟩, ?_⟩
  change dot (mixedRow LX LY (i.val + j.val)) u ≠ 0
  rw [dot_scaled _ _ _ α hscale, lowest_row LX LY z w i j hi₀ hj₀]
  exact mul_ne_zero hα (mul_ne_zero hi hj)

/-- Projective products of arbitrary linear spaces of ranks at most s+1 and t+1
have small support of parameter s+t in the registered ambient space. -/
theorem small_linear_product {a b s t : ℕ} (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b))
    (hW : Module.finrank ℂ W ≤ s + 1) (hV : Module.finrank ℂ V ≤ t + 1) :
    SmallSupport (dim a b) (s + t) (image (projectivize W) (projectivize V)) :=
  small_image (small_of_rank_le W hW) (small_of_rank_le V hV) (W863SegreEquations.projAlg_image W V)

end W863SegreAvoidance
