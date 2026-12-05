import W34R4Sharp

/-! # Difference counts inside arbitrary finite windows

Every nonzero translate of the difference set of a strong B3 set overlaps
in at most twice its cardinality minus two, where the cardinality is that
of the original B3 set. Counting distinct ordered pairs gives a uniform
square-root estimate on local populations of differences.
-/

open scoped Pointwise BigOperators
open W34Difference W34R4Interval W34Signed

namespace W34DifferenceWindows

theorem overlap_bound {A : Finset ℕ} (h : IsB3 A) {t : ℤ} (ht : t≠0) :
    (differenceSet A ∩ translateSet (differenceSet A) t).card ≤ 2*A.card-2 := by
  by_cases hin : t ∈ differenceSet A
  · obtain ⟨a,ha,b,hb,hab⟩ := mem_differenceSet.mp hin
    have hne : a≠b := by omega
    rw [← hab]
    exact (card_difference_inter_translate h ha hb hne).le
  · let π (p : Quad) : ℤ := (p.1.1:ℤ)-(p.2.1:ℤ)
    have hsub : differenceSet A ∩ translateSet (differenceSet A) t ⊆ (quadFiber A t).image π := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxD,hxT⟩
      obtain ⟨a,ha,b,hb,hab⟩ := mem_differenceSet.mp hxD
      obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hxT
      obtain ⟨c,hc,d,hd,hcd⟩ := mem_differenceSet.mp hy
      change y+t=x at hyx
      refine Finset.mem_image.mpr ⟨((a,d),(b,c)),mem_quadFiber.mpr ⟨ha,hd,hb,hc,?_⟩,hab⟩
      change (a:ℤ)+d-b-c=t
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (W34R4Sharp.r4_le_twice_card_sub_two h hin))

theorem selected_bound {A : Finset ℕ} (h : IsB3 A) {S R : Finset ℤ}
    (hS : S ⊆ differenceSet A) (h0 : 0 ∉ R)
    (hR : ∀ x ∈ S, ∀ y ∈ S, x≠y → x-y ∈ R) :
    S.card*S.card-S.card ≤ (2*A.card-2)*R.card := by
  classical
  let lag (p : ℤ × ℤ) := p.1-p.2
  have hm : (S.offDiag : Set (ℤ × ℤ)).MapsTo lag R := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨hx,hy,hn⟩
    exact hR _ hx _ hy hn
  rw [← Finset.offDiag_card,Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _t ∈ R, (2*A.card-2) := by
      apply Finset.sum_le_sum
      intro t ht
      have ht0 : t≠0 := fun heq => h0 (heq ▸ ht)
      apply le_trans _ (overlap_bound h ht0)
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hp,htp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hp
        apply Finset.mem_inter.mpr
        refine ⟨hS hx,Finset.mem_image.mpr ⟨p.2,hS hy,?_⟩⟩
        change p.1-p.2=t at htp
        change p.2+t=p.1
        omega
      · intro p hp q hq he
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        change p.1-p.2=t at hp'
        change q.1-q.2=t at hq'
        apply Prod.ext he
        change p.1=q.1 at he
        omega
    _ = _ := by simp [Nat.mul_comm]

theorem relative_window_bound {A : Finset ℕ} (h : IsB3 A) (X : Finset ℤ) :
    let S := differenceSet A ∩ X
    S.card*S.card-S.card ≤ (2*A.card-2)*((X-X).erase 0).card := by
  apply selected_bound h Finset.inter_subset_left (Finset.notMem_erase _ _)
  intro x hx y hy hxy
  exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy,Finset.sub_mem_sub
    (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2⟩

theorem interval_window_bound {A : Finset ℕ} (h : IsB3 A) (u : ℤ) (T : ℕ) :
    let S := differenceSet A ∩ Finset.Icc u (u+(T:ℤ))
    S.card*S.card-S.card ≤ (2*A.card-2)*(2*T) := by
  let R := (Finset.Icc (-(T:ℤ)) (T:ℤ)).erase 0
  have hzero : (0:ℤ) ∈ Finset.Icc (-(T:ℤ)) (T:ℤ) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hcard : R.card=2*T := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem hzero,Int.card_Icc]
    omega
  rw [← hcard]
  apply selected_bound h Finset.inter_subset_left (Finset.notMem_erase _ _)
  intro x hx y hy hxy
  obtain ⟨hx₁,hx₂⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
  obtain ⟨hy₁,hy₂⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2
  exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxy,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩

end W34DifferenceWindows
