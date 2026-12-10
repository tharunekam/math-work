import ClassifierFiveOfCut

/-! # The two endpoint eigenvalues of the distance matrix

An extremal eigenvector of either sign forces a distance cut. For
eigenvalue -4 the opposite-sign relation can only cover two equal
color classes, which is impossible on all 35 indices.
-/

namespace Cage70.Fiber

open Matrix Finset

theorem constant_of_no_cut {D : Mat} (hc : ¬ Cut D)
    {v : Vec} (hv : Flat D v) (i j : V) : v i = v j := by
  by_contra ne
  exact hc ⟨_, level_closed hv (v i), ⟨i, by simp⟩, ⟨j, by simp [ne.symm]⟩⟩

theorem opposite_of_neg_four {D : Mat} (h : Regular D) {v : Vec}
    (hv : D *ᵥ v = (-4 : ℤ) • v) (i j : V) (dij : D i j ≠ 0) :
    v i + v j = 0 := by
  have hx (i : V) : ∑ j, D i j * v j = -4 * v i := congrFun hv i
  have energy : ∑ i, ∑ j, D i j * (v i + v j)^2 = 0 := by
    have swap : ∑ i, ∑ j, D i j * (v j)^2 = ∑ i, ∑ j, D i j * (v i)^2 := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]
    have expand (i j : V) :
        D i j * (v i + v j)^2 =
        D i j * (v i)^2 + D i j * (v j)^2 + D i j * v j * (2 * v i) := by ring
    simp only [expand, sum_add_distrib]
    rw [swap]
    simp only [← Finset.sum_mul, h.rows, hx]
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by ring
  have hn (i j : V) : 0 ≤ D i j * (v i + v j)^2 := mul_nonneg (h.nonneg i j) (sq_nonneg _)
  have row := (sum_eq_zero_iff_of_nonneg
    (fun k _ => sum_nonneg fun l _ => hn k l)).mp energy i (mem_univ _)
  have e := (sum_eq_zero_iff_of_nonneg (fun l _ => hn i l)).mp row j (mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left dij)

theorem endpoints {D : Mat} (h : Regular D) (hc : ¬ Cut D)
    {v : Vec} (zero : ∑ i, v i = 0)
    (hv : D *ᵥ v = (4 : ℤ) • v ∨ D *ᵥ v = (-4 : ℤ) • v) : v = 0 := by
  rcases hv with hp | hn
  · funext i
    have e := constant_of_no_cut hc (eigen_flat h hp)
    have c : ∑ j, v j = 35 * v i := by
      calc
        _ = ∑ _j : V, v i := sum_congr rfl fun j _ => e j i
        _ = _ := by simp [V]
    change v i = 0
    omega
  · have flat : Flat D (fun i => (v i)^2) := by
      intro i j dij
      change (v i)^2 = (v j)^2
      have e := opposite_of_neg_four h hn i j dij
      rw [show v i = -v j by omega, neg_sq]
    funext i
    let A := univ.filter (fun j => v j = v i)
    have point (j : V) : v j = ind A j * (2 * v i) - v i := by
      have e : (v j)^2 = (v i)^2 := constant_of_no_cut hc flat j i
      by_cases eq : v j = v i
      · simp [ind, A, eq] <;> ring
      · have prod : (v j - v i) * (v j + v i) = 0 := by nlinarith
        have opp := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr eq)
        simp [ind, A, eq] <;> omega
    have total : ((2 : ℤ) * A.card - 35) * v i = 0 := by
      calc
        _ = ∑ j, (ind A j * (2 * v i) - v i) := by
          rw [sum_sub_distrib, ← Finset.sum_mul, sum_ind, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          norm_num <;> ring
        _ = ∑ j, v j := sum_congr rfl fun j _ => (point j).symm
        _ = 0 := zero
    exact (mul_eq_zero.mp total).resolve_left (by omega)

theorem adj_total {B D E : Mat} (h : Frame B D E) (v : Vec) :
    ∑ i, (adj B *ᵥ v) i = 6 * ∑ i, v i := by
  have ht : ∀ j, ∑ i, Bᵀ i j = 3 := h.rows
  rw [adj_vec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib,
    ← mul_sum, mass h.cols, mass ht]
  ring

theorem cut_of_extreme {B D E : Mat} (h : Frame B D E) {v : Vec} (ne : v ≠ 0)
    {k : ℤ} (hk : k = 1 ∨ k = 9) (hv : adj B ^ 2 *ᵥ v = k • v) : Cut D := by
  by_contra hc
  have sum : ∑ i, v i = 0 := by
    have e : ∑ i, (adj B *ᵥ (adj B *ᵥ v)) i = ∑ i, (k • v) i := by
      rw [Matrix.mulVec_mulVec, ← pow_two, hv]
    rw [adj_total h, adj_total h] at e
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at e
    rcases hk with rfl | rfl <;> omega
  apply ne
  apply endpoints h.points hc sum
  rw [h.square, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hv
  have ones : allOne *ᵥ v = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, allOne, sum]
  rw [ones, zero_add] at hv
  rcases hk with rfl | rfl
  · left
    funext i
    have e := congrFun hv i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
    omega
  · right
    funext i
    have e := congrFun hv i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
    omega

theorem cut_of_gram_vector {B D E : Mat} (h : Frame B D E) {v : Vec} (ne : v ≠ 0)
    {k : ℤ} (hk : k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6)
    (hv : B *ᵥ (Bᵀ *ᵥ v) = k • v) : Cut D := by
  have lin : adj B *ᵥ v = (k - 3) • v := by rw [adj_vec, hv, sub_smul]
  apply cut_of_extreme h ne (k := (k - 3) ^ 2)
  · rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  · rw [pow_two, ← Matrix.mulVec_mulVec, lin, Matrix.mulVec_smul, lin, smul_smul, pow_two]

theorem cut_of_kernel {B D E : Mat} (h : Frame B D E) {v : Vec}
    (ne : v ≠ 0) (hv : Bᵀ *ᵥ v = 0) : Cut D :=
  cut_of_gram_vector h ne (Or.inl rfl) (by rw [hv, Matrix.mulVec_zero, zero_smul])

end Cage70.Fiber

#print axioms Cage70.Fiber.endpoints
#print axioms Cage70.Fiber.cut_of_extreme
#print axioms Cage70.Fiber.cut_of_gram_vector
#print axioms Cage70.Fiber.cut_of_kernel
