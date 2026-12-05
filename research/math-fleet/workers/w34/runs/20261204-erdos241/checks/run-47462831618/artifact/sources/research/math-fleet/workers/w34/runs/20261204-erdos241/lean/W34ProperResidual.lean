import W34ProperOrderings
import W34DenseEnergy

/-! # Proper six-tuples always use a nonexceptional four-tuple residual -/

open scoped BigOperators
open W34Signed W34Difference W34R4Interval W34Energy W34PackingFamily
open W34MixedTriples W34TripleOrderings W34SixFiberCover W34ProperOrderings
open W34DenseEnergy W34ResidualInterval

namespace W34ProperResidual

theorem distinct_quad_off_difference {A : Finset ℕ} (hB3 : IsB3 A)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (a:ℤ)+(b:ℤ)-(c:ℤ)-(d:ℤ) ∉ differenceSet A := by
  intro he
  rcases mem_differenceSet.mp he with ⟨u,hu,v,hv,he⟩
  have htrip : (a ::ₘ b ::ₘ v ::ₘ (0 : Multiset ℕ)) =
      (c ::ₘ d ::ₘ u ::ₘ (0 : Multiset ℕ)) := by
    apply hB3
    · simp
    · simp
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      omega
  have ha' : a ∈ c ::ₘ d ::ₘ u ::ₘ (0 : Multiset ℕ) := by rw [← htrip]; simp
  have hb' : b ∈ c ::ₘ d ::ₘ u ::ₘ (0 : Multiset ℕ) := by rw [← htrip]; simp
  have hau : a=u := by simpa [hac,had] using ha'
  have hbu : b=u := by simpa [hbc,hbd] using hb'
  exact hab (hau.trans hbu.symm)

theorem residual_off_of_ordering {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ} {B : Block}
    (hB : B ∈ properBlocks A t) {p : Six} (hp : p ∈ blockOrderings B) :
    residual t p.1 ∉ differenceSet A := by
  have hs := (mem_sixFiber.mp (blockOrderings_subset_sixFiber hB hp)).2.2.2.2.2.2
  rcases mem_properBlocks.mp hB with ⟨hPA,hQA,_,_,hdis,_⟩
  rcases Finset.mem_image.mp hp with ⟨⟨z,w⟩,hzw,rfl⟩
  rcases Finset.mem_product.mp hzw with ⟨hz,hw⟩
  rcases mem_distinctOrderings.mp hz with ⟨_,ha,hb,_,_,hab⟩
  rcases mem_distinctOrderings.mp hw with ⟨_,hc,hd,_,_,_⟩
  have hcross {i j : ℕ} (hi : i ∈ B.1) (hj : j ∈ B.2) : i ≠ j := by
    intro he
    exact Finset.disjoint_left.mp hdis hi (he.symm ▸ hj)
  have hoff := distinct_quad_off_difference hB3 (hPA ha) (hPA hb) (hQA hc) (hQA hd)
    hab (hcross ha hc) (hcross ha hd) (hcross hb hc) (hcross hb hd)
  have hval : residual t (assembleSix (z,w)).1 =
      (z.2.1:ℤ)+(z.2.2:ℤ)-(w.2.1:ℤ)-(w.2.2:ℤ) := by
    dsimp only [W34DenseEnergy.residual, assembleSix] at hs ⊢
    omega
  rw [hval]
  exact hoff

theorem proper_interval_no_error {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    (L U : ℝ) (hLU : L<U) (hpos : ∀ x ∈ A, L ≤ (x:ℝ) ∧ (x:ℝ) ≤ U) :
    36*((properBlocks A t).card:ℝ) ≤
      ∑ p ∈ A ×ˢ A, kernel (A.card:ℝ) (U-L) (residual t p) := by
  let S := (A ×ˢ A).filter (fun p => residual t p ∉ differenceSet A)
  have hsub : properCover A t ⊆ S.sigma (fun p => quadFiber A (residual t p)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨B,hB,hp⟩
    have hm := Finset.mem_sigma.mp (blockOrderings_subset_sixFiber hB hp)
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨hm.1,residual_off_of_ordering hB3 hB hp⟩,hm.2⟩
  have hc := Finset.card_le_card hsub
  rw [card_properCover_eq, Finset.card_sigma] at hc
  have hcount : 36*((properBlocks A t).card:ℝ) ≤
      ∑ p ∈ S, (r4 A (residual t p):ℝ) := by exact_mod_cast hc
  calc
    _ ≤ ∑ p ∈ S, (r4 A (residual t p):ℝ) := hcount
    _ ≤ ∑ p ∈ S, kernel (A.card:ℝ) (U-L) (residual t p) := by
      apply Finset.sum_le_sum
      intro p hp
      exact r4_le_kernel hB3 (Finset.mem_filter.mp hp).2 L U hLU hpos
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p _ _
      have hH : 0 < U-L := sub_pos.mpr hLU
      unfold kernel
      positivity

end W34ProperResidual
