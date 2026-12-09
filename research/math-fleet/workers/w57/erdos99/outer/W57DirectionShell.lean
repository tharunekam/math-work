import Mathlib

open scoped BigOperators Classical

namespace W57.DirectionShell

/-- When all squared lengths and all mixed coefficient products agree on a family
of coefficient vectors, a single nonaxial vector restricts the family to four elements. -/
theorem nonaxial_card_le_four {ι : Type*} [Fintype ι] (S : Finset (ι → ℝ))
    {x : ι → ℝ} (hx : x∈S) {i j : ι} (hij : i≠j) (hi : x i≠0) (hj : x j≠0)
    (hsum : ∀ y∈S, (∑ k, (y k)^2)=∑ k, (x k)^2)
    (hpair : ∀ y∈S, ∀ k l, k≠l → y k*y l=x k*x l) : S.card ≤ 4 := by
  classical
  let total := ∑ k, (x k)^2
  have erase (y : ι → ℝ) :
      (∑ k∈Finset.univ.erase i, (y k)^2)+(y i)^2=∑ k, (y k)^2 :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have nz (y : ι → ℝ) (hy : y∈S) : y i≠0 := by
    intro h
    have he := hpair y hy i j hij
    rw [h,zero_mul] at he
    exact (mul_ne_zero hi hj) he.symm
  have hinj : Set.InjOn (fun y : ι → ℝ => y i) (S : Set (ι → ℝ)) := by
    intro y hy z hz he
    funext k
    by_cases h : i=k
    · simpa only [←h] using he
    · have h' := (hpair y hy i k h).trans (hpair z hz i k h).symm
      change y i=z i at he
      rw [←he] at h'
      exact mul_left_cancel₀ (nz y hy) h'
  let b := Real.sqrt (total-(x i)^2)
  have hrest : 0 ≤ total-(x i)^2 := by
    have h := erase x
    have hn : 0 ≤ ∑ k∈Finset.univ.erase i, (x k)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    change 0 ≤ (∑ k, (x k)^2)-(x i)^2
    linarith only [h,hn]
  have hbsq : b^2=total-(x i)^2 := Real.sq_sqrt hrest
  let T : Finset ℝ := {x i,-x i,b,-b}
  have hT : S.image (fun y => y i) ⊆ T := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    have hm :
        (y i)^2*(∑ k∈Finset.univ.erase i, (y k)^2)=
        (x i)^2*(∑ k∈Finset.univ.erase i, (x k)^2) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [←mul_pow,←mul_pow,hpair y hy i k (Finset.ne_of_mem_erase hk).symm]
    have ey : (∑ k∈Finset.univ.erase i, (y k)^2)=total-(y i)^2 := by
      have h := (erase y).trans (hsum y hy)
      change _ = (∑ k, (x k)^2)-(y i)^2
      linarith only [h]
    have ex : (∑ k∈Finset.univ.erase i, (x k)^2)=total-(x i)^2 := by
      change _ = (∑ k, (x k)^2)-(x i)^2
      linarith only [erase x]
    rw [ey,ex] at hm
    have hz : ((y i)^2-(x i)^2)*((y i)^2-b^2)=0 := by
      rw [hbsq]
      nlinarith only [hm]
    have root {p q : ℝ} (h : p^2-q^2=0) : p=q ∨ p=-q := by
      have he : (p-q)*(p+q)=0 := by linarith only [show (p-q)*(p+q)=p^2-q^2 by ring,h]
      rcases mul_eq_zero.mp he with e|e
      · exact Or.inl (sub_eq_zero.mp e)
      · exact Or.inr (by linarith only [e])
    simp only [T,Finset.mem_insert,Finset.mem_singleton]
    rcases mul_eq_zero.mp hz with e|e
    · rcases root e with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (root e))
  have hc : T.card ≤ 4 := by
    change (insert (x i) (insert (-x i) (insert b ({-b} : Finset ℝ)))).card ≤ 4
    have h₁ := Finset.card_insert_le (x i) (insert (-x i) (insert b {-b}))
    have h₂ := Finset.card_insert_le (-x i) (insert b {-b})
    have h₃ := Finset.card_insert_le b {-b}
    simp only [Finset.card_singleton] at h₃
    omega
  rw [←Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hT).trans hc

#print axioms nonaxial_card_le_four

end W57.DirectionShell
