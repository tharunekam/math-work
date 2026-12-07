import DiskSampling

namespace Erdos132.DiskSampling
open Finset
open scoped Classical
open Erdos132.DiskBoundaryOrder (Vec)

noncomputable def neighbours (W : Finset Vec) (P : Finset ℝ) (x : Vec) : Finset ↥W :=
  univ.filter (fun i=>radius x i∈P)

/-- Physical light sites contribute at most 8q²Jc incidences past their first,
in exact Euclidean squared coordinates. No label or orientation remains in
the conclusion. The candidate blocker sets may be larger than the hit sets. -/
theorem light_excess (A W : Finset Vec) (P : Finset ℝ) (J : ℕ) (jpos : 0<J)
    (blockers : Vec→Finset ↥W)
    (cap : ∀x∈A,(blockers x).card≤J)
    (above : ∀x∈A,∀i:↥W,i∉blockers x→∀r∈P,radius x i<r) :
    (∑x∈A,((neighbours W P x).card-1))≤8*P.card^2*J*W.card := by
  classical
  by_cases hasW : W.Nonempty
  · by_cases hasP : P.Nonempty
    · obtain ⟨w,hw⟩ := hasW
      obtain ⟨r,hr⟩ := hasP
      let W₀ : ↥W := ⟨w,hw⟩
      let P₀ : ↥P := ⟨r,hr⟩
      let pivot (x : Vec) : ↥W := if h:(neighbours W P x).Nonempty then h.choose else W₀
      have pivot_mem (x : Vec) (ha : (neighbours W P x).Nonempty) : pivot x∈neighbours W P x := by
        dsimp [pivot]
        rw [dif_pos ha]
        exact ha.choose_spec
      let row (x : Vec) := ({x}:Finset Vec) ×ˢ ((neighbours W P x).erase (pivot x))
      let E := A.biUnion row
      have disj : (↑A : Set Vec).PairwiseDisjoint row := by
        intro x _ y _ diff
        apply disjoint_left.mpr
        intro e hx hy
        exact diff ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
          (mem_singleton.mp (mem_product.mp hy).1))
      have ec : E.card=∑x∈A,((neighbours W P x).card-1) := by
        rw [card_biUnion disj]
        apply sum_congr rfl
        intro x _
        dsimp [row]
        rw [card_product,card_singleton,one_mul]
        by_cases h :(neighbours W P x).Nonempty
        · exact card_erase_of_mem (pivot_mem x h)
        · rw [Finset.not_nonempty_iff_eq_empty.mp h]
          simp
      have info {e : Vec×↥W} (he : e∈E) :
          e.1∈A ∧ e.2≠pivot e.1 ∧ e.2∈neighbours W P e.1 := by
        obtain ⟨x,hx,mem⟩ := mem_biUnion.mp he
        obtain ⟨eq,hrow⟩ := mem_product.mp mem
        have first : e.1=x := mem_singleton.mp eq
        rw [first]
        exact ⟨hx,mem_erase.mp hrow⟩
      let g : Fin (2*J) := ⟨0,by omega⟩
      let L := Fin (2*J) × ↥P
      letI : Nonempty L := ⟨(g,P₀)⟩
      let active := (univ : Finset ↥P).image (fun z=>(g,z))
      let encode (z : ℝ) : L := (g,if h:z∈P then ⟨z,h⟩ else P₀)
      let value (l : L) : ℝ := l.2
      have ac : active.card=P.card := by
        have inj : Function.Injective (fun z : ↥P=>(g,z)) := fun _ _ eq=>congrArg Prod.snd eq
        rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
      have encoding (z : ℝ) (hz : z∈P) : encode z∈active ∧ value (encode z)=z := by
        constructor
        · exact mem_image.mpr ⟨⟨z,hz⟩,mem_univ _,by simp [encode,hz]⟩
        · simp [encode,value,hz]
      have incl {x : Vec} (hx : x∈A) {i : ↥W} (hi : i∈neighbours W P x) : i∈blockers x := by
        by_contra bad
        have h := (mem_filter.mp hi).2
        exact (lt_irrefl _) (above x hx i bad _ h)
      have cardL : Fintype.card L=2*active.card*J := by
        dsimp [L]
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,ac]
        ring
      have h := partner_bound W E P pivot blockers active encode value J cardL encoding
        (fun l _=>l.2.property) (by
          intro p hp
          obtain ⟨hx,diff,hit⟩ := info hp
          have first := pivot_mem p.1 ⟨p.2,hit⟩
          exact ⟨Ne.symm diff,(mem_filter.mp first).2,(mem_filter.mp hit).2,incl hx first,incl hx hit⟩)
        (fun p hp=>cap p.1 (info hp).1) (fun p hp=>above p.1 (info hp).1)
      rwa [ec,ac] at h
    · have empty := Finset.not_nonempty_iff_eq_empty.mp hasP
      simp [empty,neighbours]
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hasW
    subst W
    simp [neighbours]

end Erdos132.DiskSampling
#print axioms Erdos132.DiskSampling.light_excess
