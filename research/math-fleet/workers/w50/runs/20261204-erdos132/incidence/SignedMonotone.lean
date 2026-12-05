import SignedCoordinates

namespace Erdos132.SignedMonotone

open Erdos132.CollinearRare Erdos132.SignedArea Erdos132.SignedCoordinates Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

variable {A : Finset Plane}

private theorem pin_separates (M : Model A)
    (mono : ∀ x ∈ A, ∀ y ∈ A, M.u x < M.u y → M.v x < M.v y)
    {p x y : Plane} (hp : p ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (px : M.u p < M.u x) (py : M.u p < M.u y) (same : dist p x = dist p y) : x = y := by
  have strict (a : Plane) (ha : a ∈ A) (b : Plane) (hb : b ∈ A)
      (pa : M.u p < M.u a) (ab : M.u a < M.u b) :
      M.value (dist p a) < M.value (dist p b) := by
    have pv := mono _ hp _ ha pa
    have av := mono _ ha _ hb ab
    have ne₁ : p ≠ a := fun h => pa.ne (congrArg M.u h)
    have ne₂ : p ≠ b := fun h => (pa.trans ab).ne (congrArg M.u h)
    rw [←M.represents _ hp _ ha ne₁,←M.represents _ hp _ hb ne₂]
    unfold area
    calc
      _ < (M.u b-M.u p)*(M.v a-M.v p) := mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr pv)
      _ ≤ (M.u b-M.u p)*(M.v b-M.v p) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (pa.trans ab).le)
  apply M.injective_u hx hy
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact (strict x hx y hy px h).ne (congrArg M.value same)
  · exact (strict y hy x hx py h).ne (congrArg M.value same.symm)

theorem monotone_bound (M : Model A)
    (positive : ∀ d ∈ A.offDiag.image (fun e => dist e.1 e.2), 0 < M.value d) :
    A.card - 1 ≤ (rareDistances A).card := by
  classical
  rcases A.eq_empty_or_nonempty with h | active
  · simp [h]
  have order (x) (hx : x ∈ A) (y) (hy : y ∈ A) (h : M.u x < M.u y) : M.v x < M.v y := by
    apply increasing_at_of_pos M hx hy h
    exact positive _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,
      fun eq => h.ne (congrArg M.u eq)⟩,rfl⟩)
  have rare {d : ℝ} (hd : d ∈ A.offDiag.image (fun e => dist e.1 e.2)) :
      d ∈ rareDistances A := by
    apply mem_filter.mpr
    refine ⟨hd,realized_pos hd,(multiplicity_le_forward M d).trans ?_⟩
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      exact (mem_offDiag.mp (mem_filter.mp he).1).1
    · rintro ⟨p,a⟩ hpa ⟨q,b⟩ hqb eq
      change p = q at eq
      subst q
      obtain ⟨h₁,ha,lt₁⟩ := mem_filter.mp hpa
      obtain ⟨h₂,hb,lt₂⟩ := mem_filter.mp hqb
      have p₁ := mem_offDiag.mp h₁
      have p₂ := mem_offDiag.mp h₂
      exact Prod.ext rfl (pin_separates M order p₁.1 p₁.2.1 p₂.2.1 lt₁ lt₂ (ha.trans hb.symm))
  obtain ⟨m,hm,hmin⟩ := A.exists_min_image M.u active
  rw [←card_erase_of_mem hm]
  apply card_le_card_of_injOn (fun x => dist m x)
  · intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact rare (mem_image.mpr ⟨(m,x),mem_offDiag.mpr ⟨hm,hx,ne.symm⟩,rfl⟩)
  · intro x hx y hy eq
    obtain ⟨nx,hx⟩ := mem_erase.mp hx
    obtain ⟨ny,hy⟩ := mem_erase.mp hy
    have mx := lt_of_le_of_ne (hmin x hx) (fun h => nx (M.injective_u hm hx h).symm)
    have my := lt_of_le_of_ne (hmin y hy) (fun h => ny (M.injective_u hm hy h).symm)
    exact pin_separates M order hm hx hy mx my eq

/-- Any nondegenerate signed-product representation of a configuration with
at least three sites proves the two-distance assertion. -/
theorem two_rare (M : Model A) (size : 3 ≤ A.card)
    (nonzero : ∀ d ∈ A.offDiag.image (fun e => dist e.1 e.2), M.value d ≠ 0) :
    2 ≤ (rareDistances A).card := by
  classical
  let D := A.offDiag.image (fun e => dist e.1 e.2)
  by_cases hpos : ∃ d ∈ D, 0 < M.value d
  · by_cases hneg : ∃ d ∈ D, M.value d < 0
    · exact mixed_signs M hpos hneg
    · have allpos (d : ℝ) (hd : d ∈ D) : 0 < M.value d :=
        lt_of_le_of_ne (le_of_not_gt (fun h => hneg ⟨d,hd,h⟩)) (nonzero d hd).symm
      have hn := monotone_bound M allpos
      omega
  · have allneg (d : ℝ) (hd : d ∈ D) : 0 < M.reflect.value d := by
      have h := lt_of_le_of_ne (le_of_not_gt (fun h => hpos ⟨d,hd,h⟩)) (nonzero d hd)
      change 0 < -M.value d
      linarith
    have hn := monotone_bound M.reflect allneg
    omega

end Erdos132.SignedMonotone

#print axioms Erdos132.SignedMonotone.monotone_bound
#print axioms Erdos132.SignedMonotone.two_rare
