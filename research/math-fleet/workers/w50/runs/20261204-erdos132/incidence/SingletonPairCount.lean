import SingletonFieldChart

namespace Erdos132.SingletonDistanceField
open Finset
open scoped Classical

/-- In any two-anchor field chart, a squared distance outside its frozen subfield
occurs on at most four ordered (equivalently two unordered) distinct pairs. -/
theorem ordered_pair_cap (F : Subfield ℝ) (B : Finset XY) {s d : ℝ}
    (hs : s∈F) (nz : s≠0) (foreign : d∉F)
    (coords : ∀ p∈B, p.1∈F ∧ p.2^2∈F)
    (palette : ∀ p∈B, ∀ q∈B, chartSq s p q=d ∨ chartSq s p q∈F) :
    (B.offDiag.filter (fun e => chartSq s e.1 e.2=d)).card≤4 := by
  classical
  let pairs := B.offDiag.filter (fun e => chartSq s e.1 e.2=d)
  change pairs.card≤4
  obtain empty|⟨⟨a,b⟩,hab⟩ := pairs.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨h0,hit⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp h0
  let u := a.2
  let v := b.2
  have classes := horizontal_classes F B hs nz foreign coords palette ha hb hit
  let slice := fun (y : ℝ) => (B.filter (fun p => p.2=y)).image Prod.fst
  have fromSlice {y z : ℝ} (hz : z∈slice y) : (z,y)∈B := by
    obtain ⟨⟨x,w⟩,hw,e⟩ := Finset.mem_image.mp hz
    obtain ⟨inside,hy⟩ := Finset.mem_filter.mp hw
    change x=z at e
    change w=y at hy
    simpa only [←e,←hy] using inside
  have toSlice {p : XY} (hp : p∈B) {y : ℝ} (hy : p.2=y) : p.1∈slice y :=
    Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hy⟩,rfl⟩
  let rect := (slice u) ×ˢ (slice v)
  let forward := fun (p : ℝ×ℝ) => ((p.1,u),(p.2,v))
  let backward := fun (p : ℝ×ℝ) => ((p.2,v),(p.1,u))
  have sub : pairs⊆(rect.image forward)∪(rect.image backward) := by
    rintro ⟨p,q⟩ mem
    obtain ⟨both,marked⟩ := Finset.mem_filter.mp mem
    obtain ⟨hp,hq,_⟩ := Finset.mem_offDiag.mp both
    rcases (classes p hp q hq).mp marked with ⟨pu,qv⟩|⟨pv,qu⟩
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨(p.1,q.1),Finset.mem_product.mpr ⟨toSlice hp pu,toSlice hq qv⟩,?_⟩
      exact Prod.ext (Prod.ext rfl pu.symm) (Prod.ext rfl qv.symm)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(q.1,p.1),Finset.mem_product.mpr ⟨toSlice hq qu,toSlice hp pv⟩,?_⟩
      exact Prod.ext (Prod.ext rfl pv.symm) (Prod.ext rfl qu.symm)
  have cap : rect.card≤2 := by
    rw [show rect.card=(slice u).card*(slice v).card from Finset.card_product _ _]
    apply cross_count _ _ (d/s-(u-v)^2)
    intro x hx y hy
    have md := (classes (x,u) (fromSlice hx) (y,v) (fromSlice hy)).mpr (Or.inl ⟨rfl,rfl⟩)
    change s*((x-y)^2+(u-v)^2)=d at md
    apply (eq_sub_iff_add_eq).mpr
    apply (eq_div_iff nz).mpr
    linear_combination md
  have count := Finset.card_le_card sub
  have join := Finset.card_union_le (rect.image forward) (rect.image backward)
  have f : (rect.image forward).card≤rect.card := Finset.card_image_le
  have bwd : (rect.image backward).card≤rect.card := Finset.card_image_le
  omega

end Erdos132.SingletonDistanceField
#print axioms Erdos132.SingletonDistanceField.ordered_pair_cap
