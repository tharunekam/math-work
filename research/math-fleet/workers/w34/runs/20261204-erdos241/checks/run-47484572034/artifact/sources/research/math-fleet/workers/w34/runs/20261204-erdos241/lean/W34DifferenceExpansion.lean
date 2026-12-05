import W34GroupSigned

/-! # Expansion of a selected set of nonzero differences

For any strong B3 set in an abelian group, adding any subset of the labels
to any family of nonzero differences produces many values outside the
original set. The estimate also applies to translated interval windows.
-/

open scoped Pointwise BigOperators

namespace W34DifferenceExpansion

open W34GroupSigned

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem external_fiber_le_two {A S B : Finset G} (h : IsB3 A) (hB : B ⊆ A)
    (hS : ∀ d ∈ S, ∃ a ∈ A, ∃ b ∈ A, a-b=d) {x : G} (hx : x ∉ A) :
    ((S ×ˢ B).filter fun p => p.1+p.2=x).card ≤ 2 := by
  classical
  let proj (p : Triple G) := (p.1.1-p.2,p.1.2)
  have hsub : ((S ×ˢ B).filter fun p => p.1+p.2=x) ⊆ (tripleFiber A x).image proj := by
    rintro ⟨d,c⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hp,hx'⟩
    rcases Finset.mem_product.mp hp with ⟨hd,hc⟩
    rcases hS d hd with ⟨a,ha,b,hb,hab⟩
    change d+c=x at hx'
    refine Finset.mem_image.mpr ⟨((a,c),b),mem_tripleFiber.mpr ⟨ha,hB hc,hb,?_⟩,?_⟩
    · change a+c-b=x
      calc
        _ = (a-b)+c := by abel
        _ = x := by rw [hab,hx']
    · exact Prod.ext hab rfl
  have hcard : (tripleFiber A x).card ≤ 2 := by
    rcases (tripleFiber A x).eq_empty_or_nonempty with hem | ⟨⟨⟨a,c⟩,b⟩,hp⟩
    · simp [hem]
    · rw [tripleFiber_eq_swaps h hx hp]
      exact Finset.card_le_two
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard)

theorem expansion {A S B T : Finset G} (h : IsB3 A) (hB : B ⊆ A) (h0 : 0 ∉ S)
    (hS : ∀ d ∈ S, ∃ a ∈ A, ∃ b ∈ A, a-b=d)
    (hT : ∀ d ∈ S, ∀ c ∈ B, d+c ∈ T) :
    S.card*B.card ≤ S.card + 2*(T \ A).card := by
  classical
  let U := S ×ˢ B
  let outside (p : G × G) : Prop := p.1+p.2 ∉ A
  let good := U.filter outside
  let bad := U.filter fun p => ¬outside p
  have hbad : bad.card≤S.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · rintro ⟨d,c⟩ hp ⟨e,v⟩ hq he
      change d=e at he
      subst e
      rcases Finset.mem_filter.mp hp with ⟨hp,hp'⟩
      rcases Finset.mem_filter.mp hq with ⟨hq,hq'⟩
      rcases Finset.mem_product.mp hp with ⟨hd,hc⟩
      rcases Finset.mem_product.mp hq with ⟨_,hv⟩
      change ¬ d+c ∉ A at hp'
      change ¬ d+v ∉ A at hq'
      have hh := pair_sum_unique h (not_not.mp hp') (hB hv) (not_not.mp hq') (hB hc)
        (show (d+c)+v=(d+v)+c by abel)
      rcases hh with hh | hh
      · exact Prod.ext rfl hh.2.symm
      · have hz : d=0 := add_right_cancel (show d+c=0+c by simpa using hh.1)
        exact (h0 (hz ▸ hd)).elim
  have hmap : (good : Set (G × G)).MapsTo (fun p => p.1+p.2) ((T \ A : Finset G) : Set G) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp,hp'⟩
    rcases Finset.mem_product.mp hp with ⟨hd,hc⟩
    exact Finset.mem_sdiff.mpr ⟨hT _ hd _ hc,hp'⟩
  have hgood : good.card ≤ 2*(T \ A).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ _x ∈ T \ A, 2 := by
        apply Finset.sum_le_sum
        intro x hx
        have hsub : good.filter (fun p => p.1+p.2=x) ⊆ U.filter (fun p => p.1+p.2=x) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp,heq⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,heq⟩
        exact (Finset.card_le_card hsub).trans (external_fiber_le_two h hB hS (Finset.mem_sdiff.mp hx).2)
      _ = _ := by simp [Nat.mul_comm]
  have hpart : good.card+bad.card=U.card := Finset.card_filter_add_card_filter_not outside
  change good.card+bad.card=(S ×ˢ B).card at hpart
  rw [Finset.card_product] at hpart
  omega

theorem sumset_expansion {A S B : Finset G} (h : IsB3 A) (hB : B ⊆ A) (h0 : 0 ∉ S)
    (hS : S ⊆ A-A) :
    S.card*B.card ≤ S.card + 2*((S+B) \ A).card := by
  apply expansion h hB h0
  · intro d hd
    exact Finset.mem_sub.mp (hS hd)
  · intro d hd c hc
    exact Finset.add_mem_add hd hc

end W34DifferenceExpansion
