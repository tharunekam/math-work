import W863SegreEquations
import Mathlib.Data.Fin.Tuple.Basic

/-! Explicit normalized affine Segre coordinates in the registered Hermitian
projector model. On a nonzero diagonal chart, the inverse reads ratios of
entries in a single column. -/

namespace W863SegreAffine

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863SegreCalculus W863SegreProduct
open scoped BigOperators

variable {a b : ℕ}

def fill {n : ℕ} (i : Fin (n + 1)) (u : Fin n → ℂ) : Coordinates n := i.insertNth 1 u

theorem fill_same {n : ℕ} (i : Fin (n + 1)) (u : Fin n → ℂ) : fill i u i = 1 :=
  Fin.insertNth_apply_same _ _ _

theorem fill_other {n : ℕ} (i : Fin (n + 1)) (u : Fin n → ℂ) (h : Fin n) :
    fill i u (i.succAbove h) = u h := Fin.insertNth_apply_succAbove _ _ _ _

theorem fill_ne_zero {n : ℕ} (i : Fin (n + 1)) (u : Fin n → ℂ) : fill i u ≠ 0 := by
  intro h
  exact one_ne_zero ((fill_same i u).symm.trans (congrFun h i))

noncomputable def coords {n : ℕ} (i : Fin (n + 1)) (z : Coordinates n) : Fin n → ℂ :=
  fun h => z (i.succAbove h) / z i

theorem fill_coords {n : ℕ} (i : Fin (n + 1)) (z : Coordinates n) (hi : z i ≠ 0) :
    fill i (coords i z) = (z i)⁻¹ • z := by
  funext r
  by_cases he : r = i
  · subst r
    exact (fill_same i _).trans (inv_mul_cancel₀ hi).symm
  · obtain ⟨h, rfl⟩ := Fin.exists_succAbove_eq he
    rw [fill_other]
    change z (i.succAbove h) / z i = (z i)⁻¹ * z (i.succAbove h)
    rw [div_eq_mul_inv, mul_comm]

theorem projPt_fill_coords {n : ℕ} (i : Fin (n + 1)) (z : Coordinates n) (hi : z i ≠ 0) :
    projPt (fill i (coords i z)) = projPt z := by
  have hz : z ≠ 0 := fun h => hi (congrFun h i)
  exact (projPt_eq_iff (fill_ne_zero i _) hz).mpr
    ⟨_, inv_ne_zero hi, fun r => congrFun (fill_coords i z hi) r⟩

noncomputable def lift (i : Fin (a + 1)) (j : Fin (b + 1)) (u : HChartSpace (a + b)) :
    Coordinates (dim a b) :=
  tensor (fill i (fun h => u (h.castAdd b))) (fill j (fun h => u (Fin.natAdd a h)))

theorem lift_pivot (i : Fin (a + 1)) (j : Fin (b + 1)) (u : HChartSpace (a + b)) :
    lift i j u (index a b (i, j)) = 1 := by
  simp only [lift, tensor_apply, fill_same, one_mul]

theorem lift_ne_zero (i : Fin (a + 1)) (j : Fin (b + 1)) (u : HChartSpace (a + b)) :
    lift i j u ≠ 0 := fun h => one_ne_zero ((lift_pivot i j u).symm.trans (congrFun h _))

theorem normalized_ratio {n : ℕ} (z : Coordinates n) (p h : Fin (n + 1)) (hp : z p = 1) :
    projPt z (h, p) / projPt z (p, p) = z h := by
  have hn : z ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  let N := ∑ i, z i * star (z i)
  have hN : N ≠ 0 := sum_mul_star_ne_zero hn
  change (z h * star (z p) / N) / (z p * star (z p) / N) = z h
  simp [hp, div_eq_mul_inv, mul_assoc, hN]

noncomputable def read (i : Fin (a + 1)) (j : Fin (b + 1)) (M : HSpace (dim a b)) :
    HChartSpace (a + b) :=
  let p := index a b (i, j)
  Fin.append (fun h => M (index a b (i.succAbove h, j), p) / M (p, p))
    (fun h => M (index a b (i, j.succAbove h), p) / M (p, p))

theorem read_lift (i : Fin (a + 1)) (j : Fin (b + 1)) (u : HChartSpace (a + b)) :
    read i j (projPt (lift i j u)) = u := by
  have left (h : Fin a) :
      projPt (lift i j u) (index a b (i.succAbove h, j), index a b (i, j)) /
      projPt (lift i j u) (index a b (i, j), index a b (i, j)) = u (h.castAdd b) := by
    rw [normalized_ratio _ _ _ (lift_pivot i j u)]
    simp only [lift, tensor_apply, fill_other, fill_same, mul_one]
  have right (h : Fin b) :
      projPt (lift i j u) (index a b (i, j.succAbove h), index a b (i, j)) /
      projPt (lift i j u) (index a b (i, j), index a b (i, j)) = u (Fin.natAdd a h) := by
    rw [normalized_ratio _ _ _ (lift_pivot i j u)]
    simp only [lift, tensor_apply, fill_other, fill_same, one_mul]
  exact (congrArg₂ (fun (v : Fin a → ℂ) (w : Fin b → ℂ) => Fin.append v w)
    (funext left) (funext right)).trans Fin.append_castAdd_natAdd

theorem image_point (i : Fin (a + 1)) (j : Fin (b + 1)) (u : HChartSpace (a + b)) :
    projPt (lift i j u) ∈ image (projectivize (⊤ : Submodule ℂ (Coordinates a)))
      (projectivize (⊤ : Submodule ℂ (Coordinates b))) := by
  let z := fill i (fun h => u (h.castAdd b))
  let w := fill j (fun h => u (Fin.natAdd a h))
  exact ⟨projPt z, ⟨z, by trivial, fill_ne_zero i _, rfl⟩,
    projPt w, ⟨w, by trivial, fill_ne_zero j _, rfl⟩, (projPt_tensor z w).symm⟩

end W863SegreAffine
