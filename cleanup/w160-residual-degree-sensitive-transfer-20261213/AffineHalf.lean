import ChainRegions

namespace W160DegreeTransfer
open scoped BigOperators

/-- Copositivity of a two-variable quadratic slack form. -/
theorem affine_slack_nonneg (a b c x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : c ≤ 0 ∨ c^2 ≤ a*b) :
    0 ≤ a*x^2 + b*y^2 - 2*c*x*y := by
  by_cases h : c ≤ 0
  · have h1 := mul_nonneg ha (sq_nonneg x)
    have h2 := mul_nonneg hb (sq_nonneg y)
    have h3 := mul_nonneg (neg_nonneg.mpr h) (mul_nonneg hx hy)
    nlinarith only [h1,h2,h3]
  have hpos : 0 < c := lt_of_not_ge h
  have hcs : c^2 ≤ a*b := hc.resolve_left h
  have hap : 0 < a := by
    by_contra! hle
    have hz : a = 0 := le_antisymm hle ha
    rw [hz, zero_mul] at hcs
    exact (not_le_of_gt (pow_pos hpos 2)) hcs
  have h1 := sq_nonneg (a*x-c*y)
  have h2 := mul_nonneg (sub_nonneg.mpr hcs) (sq_nonneg y)
  have hp : 0 ≤ a*(a*x^2 + b*y^2 - 2*c*x*y) := by
    nlinarith only [h1,h2]
  by_contra! hn
  exact (not_le_of_gt (mul_neg_of_pos_of_neg hap hn)) hp

theorem affine_bernstein_bound (L E F C s : ℝ)
    (hE : E ≤ L) (hF : F ≤ L) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : C ≤ L ∨ (C-L)^2 ≤ (L-E)*(L-F)) :
    (1-s)^2*E + s^2*F + 2*(1-s)*s*C ≤ L := by
  have h := affine_slack_nonneg (L-E) (L-F) (C-L) (1-s) s
    (sub_nonneg.mpr hE) (sub_nonneg.mpr hF) (sub_nonneg.mpr hs1) hs
    (hc.imp (fun h => sub_nonpos.mpr h) id)
  nlinarith only [h]

variable {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]

theorem affine_B_scale_left (c : ℝ) (a b : V → ℝ) :
    B R (fun i => c*a i) b = c*B R a b := by
  unfold B
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem affine_B_scale_right (symm : ∀ i j, R i j ↔ R j i)
    (c : ℝ) (a b : V → ℝ) :
    B R a (fun i => c*b i) = c*B R a b := by
  rw [B_comm R symm a, affine_B_scale_left, B_comm R symm b a]

theorem affine_energy (symm : ∀ i j, R i j ↔ R j i)
    (u v : V → ℝ) (s : ℝ) :
    B R (along u v s) (along u v s) =
      (1-s)^2*B R u u + s^2*B R v v + 2*(1-s)*s*B R u v := by
  let a : V → ℝ := fun i => (1-s)*u i
  let b : V → ℝ := fun i => s*v i
  change B R (fun i => a i + b i) (fun i => a i + b i) = _
  rw [B_add_left R a b, B_add_right R symm a a b,
    B_add_right R symm b a b]
  dsimp only [a, b]
  rw [affine_B_scale_left R (1-s) u (fun i => (1-s)*u i),
    affine_B_scale_left R (1-s) u (fun i => s*v i),
    affine_B_scale_left R s v (fun i => (1-s)*u i),
    affine_B_scale_left R s v (fun i => s*v i)]
  rw [affine_B_scale_right R symm (1-s) u u,
    affine_B_scale_right R symm s u v,
    affine_B_scale_right R symm (1-s) v u,
    affine_B_scale_right R symm s v v,
    B_comm R symm v u]
  ring

/-- Interpolate feasible endpoint halves with a certified quadratic energy bound. -/
theorem affine_sparse_half (symm : ∀ i j, R i j ↔ R j i)
    (x y u v : V → ℝ) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ x i)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ y i)
    (hm : (∑ i, u i) = 1/2) (hn : (∑ i, v i) = 1/2)
    (he : B R u u ≤ 1/25) (hf : B R v v ≤ 1/25)
    (hc : B R u v ≤ 1/25 ∨
      (B R u v-1/25)^2 ≤ (1/25-B R u u)*(1/25-B R v v)) :
    ∃ w : V → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ along x y s i) ∧
      (∑ i, w i) = 1/2 ∧ B R w w ≤ 1/25 := by
  refine ⟨along u v s, ?_, ?_, ?_⟩
  · intro i
    unfold along
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (hu i).1)
        (mul_nonneg hs (hv i).1),
      add_le_add (mul_le_mul_of_nonneg_left (hu i).2 (sub_nonneg.mpr hs1))
        (mul_le_mul_of_nonneg_left (hv i).2 hs)⟩
  · simp only [along, Finset.sum_add_distrib, ← Finset.mul_sum, hm, hn]
    ring
  · rw [affine_energy R symm]
    exact affine_bernstein_bound _ _ _ _ s he hf hs hs1 hc

end W160DegreeTransfer
