import W863SegreAffine
import W863FlagGeometry

/-! The normalized affine Segre parametrizations cover exactly the relative
open chart where the chosen joint diagonal coordinate does not vanish. -/

namespace W863SegreChartCover

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863SegreCalculus W863SegreProduct W863SegreAffine W863FlagGeometry

variable {a b : ℕ}

def ambientChart (i : Fin (a + 1)) (j : Fin (b + 1)) : Set (HSpace (dim a b)) :=
  {M | M (index a b (i, j), index a b (i, j)) ≠ 0}

theorem isOpen_ambientChart (i : Fin (a + 1)) (j : Fin (b + 1)) : IsOpen (ambientChart i j) :=
  isOpen_ne_fun (continuous_apply _) continuous_const

theorem diagonal_tensor {M : HSpace a} {N : HSpace b} (i : Fin (a + 1)) (j : Fin (b + 1)) :
    matrixTensor M N (index a b (i, j), index a b (i, j)) = M (i, i) * N (j, j) := by
  simp only [matrixTensor, Equiv.symm_apply_apply]

theorem diagonal_projPt_iff {n : ℕ} (z : Coordinates n) (hz : z ≠ 0) (i : Fin (n + 1)) :
    projPt z (i, i) ≠ 0 ↔ z i ≠ 0 := by
  constructor
  · intro h e
    apply h
    simp [projPt, e]
  · intro h
    exact div_ne_zero (mul_ne_zero h (star_ne_zero.mpr h)) (sum_mul_star_ne_zero hz)

theorem lift_in_chart (i : Fin (a + 1)) (j : Fin (b + 1)) (u : HChartSpace (a + b)) :
    projPt (W863SegreAffine.lift i j u) ∈ ambientChart i j :=
  (diagonal_projPt_iff _ (lift_ne_zero i j u) _).mpr
    (fun h => one_ne_zero ((lift_pivot i j u).symm.trans h))

theorem exists_chart_of_mem {M : HSpace (dim a b)} (hM : M ∈ image (Full a) (Full b)) :
    ∃ (i : Fin (a + 1)) (j : Fin (b + 1)), M ∈ ambientChart i j := by
  obtain ⟨x, hx, y, hy, he⟩ := hM
  obtain ⟨i, hi⟩ := W863PlanePresentation.exists_chart ⊤ (⟨x, hx⟩ : Full a)
  obtain ⟨j, hj⟩ := W863PlanePresentation.exists_chart ⊤ (⟨y, hy⟩ : Full b)
  refine ⟨i, j, ?_⟩
  change M (index a b (i, j), index a b (i, j)) ≠ 0
  rw [← he, diagonal_tensor]
  exact mul_ne_zero hi hj

theorem chart_image (i : Fin (a + 1)) (j : Fin (b + 1)) :
    (fun u => projPt (W863SegreAffine.lift i j u)) '' Set.univ =
      image (Full a) (Full b) ∩ ambientChart i j := by
  ext M
  constructor
  · rintro ⟨u, _, rfl⟩
    exact ⟨image_point i j u, lift_in_chart i j u⟩
  · rintro ⟨⟨x, ⟨z, _, hz, hzx⟩, y, ⟨w, _, hw, hwy⟩, he⟩, hM⟩
    subst x
    subst y
    have hdiag : projPt z (i, i) * projPt w (j, j) ≠ 0 := by
      change M (index a b (i, j), index a b (i, j)) ≠ 0 at hM
      rwa [← he, diagonal_tensor] at hM
    have hi : z i ≠ 0 := (diagonal_projPt_iff z hz i).mp (fun he => hdiag (by rw [he, zero_mul]))
    have hj : w j ≠ 0 := (diagonal_projPt_iff w hw j).mp (fun he => hdiag (by rw [he, mul_zero]))
    refine ⟨Fin.append (coords i z) (coords j w), Set.mem_univ _, ?_⟩
    simp only [W863SegreAffine.lift, Fin.append_left, Fin.append_right, projPt_tensor,
      projPt_fill_coords i z hi, projPt_fill_coords j w hj]
    exact he

end W863SegreChartCover
