import FrequencyBudget

namespace Erdos132.SixFrequency

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Under the six-site counterexample hypothesis, all distances except possibly
that of one unordered pair lie in two distinct positive length classes. -/
theorem almost_two (A : Finset Plane) (hn : A.card = 6) (hr : (rareDistances A).card < 2) :
    ∃ (p q : Plane) (a b : ℝ), p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ 0 < a ∧ 0 < b ∧ a ≠ b ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
        dist x y = a ∨ dist x y = b := by
  classical
  let D := A.offDiag.image (fun z => dist z.1 z.2)
  let F := D.filter (fun d => 6 < pairMultiplicity A d)
  have hpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hd
    exact dist_pos.mpr (mem_offDiag.mp hxy).2.2
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by omega : 1 < A.card)
  by_cases hf : 1 < F.card
  · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hf
    have haD := (mem_filter.mp ha).1
    have hbD := (mem_filter.mp hb).1
    let E := fun d : ℝ => A.offDiag.filter (fun z => dist z.1 z.2 = d)
    let T := A.offDiag \ (E a ∪ E b)
    have hdist : Disjoint (E a) (E b) := by
      refine disjoint_left.mpr (fun z h₁ h₂ => hab ?_)
      exact (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
    have least (d : ℝ) (hd : d ∈ F) : 14 ≤ (E d).card := by
      have h := (mem_filter.mp hd).2
      change 6 < (E d).card / 2 at h
      omega
    have hT : T.card ≤ 2 := by
      have sub : E a ∪ E b ⊆ A.offDiag := union_subset (filter_subset _ _) (filter_subset _ _)
      change (A.offDiag \ (E a ∪ E b)).card ≤ 2
      rw [card_sdiff_of_subset sub,card_union_of_disjoint hdist,offDiag_card,hn]
      have h₁ := least a ha
      have h₂ := least b hb
      omega
    have memT {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
        (x,y) ∈ T ↔ dist x y ≠ a ∧ dist x y ≠ b := by
      simp [T,E,hx,hy,hne]
    by_cases hex : T.Nonempty
    · obtain ⟨⟨p,q⟩,hpqT⟩ := hex
      obtain ⟨hp,hq,hpq⟩ := mem_offDiag.mp (mem_sdiff.mp hpqT).1
      obtain ⟨h₁,h₂⟩ := (memT hp hq hpq).mp hpqT
      have hrev : (q,p) ∈ T := (memT hq hp hpq.symm).mpr (by rw [dist_comm]; exact ⟨h₁,h₂⟩)
      have hp2 : (p,q) ≠ (q,p) := fun he => hpq (congrArg Prod.fst he)
      have eqT : T = {(p,q),(q,p)} := by
        apply Eq.symm
        apply eq_of_subset_of_card_le
        · exact insert_subset hpqT (singleton_subset_iff.mpr hrev)
        · simpa [hp2] using hT
      refine ⟨p,q,a,b,hp,hq,hpq,hpos _ haD,hpos _ hbD,hab,?_⟩
      intro x hx y hy hxy hneq hneq'
      by_contra! h
      have hxyT := (memT hx hy hxy).mpr h
      simp [eqT,hneq,hneq'] at hxyT
    · refine ⟨u,v,a,b,hu,hv,huv,hpos _ haD,hpos _ hbD,hab,?_⟩
      intro x hx y hy hxy _ _
      by_contra! h
      exact hex ⟨(x,y),(memT hx hy hxy).mpr h⟩
  · have hsub : D ⊆ F ∪ rareDistances A := by
      intro d hd
      by_cases h : 6 < pairMultiplicity A d
      · exact mem_union_left _ (mem_filter.mpr ⟨hd,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,by omega⟩)
    have hD : D.card ≤ 2 := by
      have h := (card_le_card hsub).trans (card_union_le F (rareDistances A))
      omega
    let a := dist u v
    have ha : a ∈ D := mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,huv⟩,rfl⟩
    have colors : ∃ b : ℝ, 0 < b ∧ a ≠ b ∧ ∀ d ∈ D, d = a ∨ d = b := by
      by_cases hx : (D.erase a).Nonempty
      · obtain ⟨b,hb⟩ := hx
        have hh : (D.erase a).card ≤ 1 := by rw [card_erase_of_mem ha]; omega
        refine ⟨b,hpos _ (mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,?_⟩
        intro d hd
        by_cases he : d = a
        · exact Or.inl he
        · exact Or.inr (card_le_one.mp hh d (mem_erase.mpr ⟨he,hd⟩) b hb)
      · refine ⟨a+1,by have := hpos _ ha; linarith,by linarith,?_⟩
        intro d hd
        by_cases he : d = a
        · exact Or.inl he
        · exact (hx ⟨d,mem_erase.mpr ⟨he,hd⟩⟩).elim
    obtain ⟨b,hb,hab,hcol⟩ := colors
    exact ⟨u,v,a,b,hu,hv,huv,hpos _ ha,hb,hab,fun x hx y hy hxy _ _ =>
      hcol _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩)⟩

end Erdos132.SixFrequency

#print axioms Erdos132.SixFrequency.almost_two
