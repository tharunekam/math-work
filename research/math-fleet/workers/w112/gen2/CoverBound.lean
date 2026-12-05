import SmallCover
import CentralCover
import CommonApex
import MinimalPresentation

/-! A codimension bound for the unused-ridge covering condition. -/
namespace W112.CoverBound

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CoverProjection
open W112.RidgeTransport W112.SmallCover W112.CentralCover W112.CommonApex

variable {m n : ℕ}

/-- If one member of a size-k cover has no private vertex, any different ridge can be
placed last. The tight-cut theorem supplies a private vertex for every earlier ridge if
the exterior graph disconnects. -/
theorem removable_at_equality_of_nonprivate {R : Family m} {r s : Face m}
    (degrees : ∀ t ∈ R, t.card=n) (budget : R.card=m-n)
    (hr : r ∈ R) (hs : s ∈ R) (different : s ≠ r)
    (nonprivate : ∀ v ∈ s, ∃ t ∈ R, t ≠ s ∧ v ∈ t) : Removable R := by
  classical
  let P := R.erase r
  have fresh : r ∉ P := Finset.notMem_erase _ _
  have degP (t : Face m) (ht : t ∈ P) : t.card = n := degrees t (Finset.mem_erase.mp ht).2
  have count : P.card+1=m-n := by
    have pos := Finset.card_pos.mpr ⟨r,hr⟩
    change (R.erase r).card+1=m-n
    rw [Finset.card_erase_of_mem hr]
    omega
  have prior := removable_of_small degP (by omega)
  have joined : W112.ExteriorCut.Joined P r := by
    by_contra fail
    obtain ⟨v,vs,vr,only⟩ := W112.ExteriorCut.private_vertex_of_not_joined
      (degrees r hr) fresh degP count fail s (Finset.mem_erase.mpr ⟨different,hs⟩)
    obtain ⟨t,ht,ts,vt⟩ := nonprivate v vs
    have tr : t ≠ r := fun e => vr (e ▸ vt)
    exact ts (only t (Finset.mem_erase.mpr ⟨tr,ht⟩) vt)
  have all := Removable.insert prior joined
  simpa only [P,Finset.insert_erase hr] using all

/-- The registered conclusion for a family of at most m−n unused ridges covering
every candidate top face with at least three missing ridges. -/
theorem registered_extension_of_bounded_cover {X R : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (verts : ∀ v : Fin m, {v} ∈ X)
    (ac : Acyclic X) (degree : ∀ r ∈ R, r.card=n) (budget : R.card ≤ m-n)
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact dimension_one X hX hd verts ac
    | succ p =>
      by_cases lt : R.card < m-(p+2)
      · exact registered_extension_of_small_cover (by omega) hX hd verts ac degree lt unused cover
      have eq : R.card=m-(p+2) := by omega
      by_cases apex : ∃ a : Fin m, ∀ r ∈ R, a ∉ r
      · obtain ⟨a,off⟩ := apex
        exact extend_of_common_apex hX hd ac a degree off unused cover
      have covers (v : Fin m) : ∃ r ∈ R, v ∈ r := by
        by_contra no
        exact apex ⟨v,fun r hr vr => no ⟨r,hr,vr⟩⟩
      obtain ⟨t,_,size⟩ := hd.1
      obtain ⟨a,_⟩ := Finset.card_pos.mp (by omega : 0<t.card)
      obtain ⟨r0,hr0,_⟩ := covers a
      have nonempty : R.Nonempty := ⟨r0,hr0⟩
      by_cases minimal : ∀ r ∈ R, ∃ v ∈ r, ∀ s ∈ R, v ∈ s → s=r
      · obtain ⟨Y,x,y,inj,off,inside,shape,varies,sz,out⟩ :=
          W112.MinimalPresentation.central_presentation nonempty degree eq covers minimal
        exact extend_of_central_presentation hX hd ac nonempty degree unused cover Y x y
          inj off inside shape varies sz out
      · have ex : ∃ s ∈ R, ¬∃ v ∈ s, ∀ j ∈ R, v ∈ j → j=s := by
          by_contra! all
          exact minimal all
        obtain ⟨s,hs,fail⟩ := ex
        have other (v : Fin m) (vs : v ∈ s) : ∃ j ∈ R, j≠s ∧ v ∈ j := by
          by_contra none
          apply fail
          refine ⟨v,vs,?_⟩
          intro j hj vj
          by_contra ne
          exact none ⟨j,hj,ne,vj⟩
        have outside : ¬(Finset.univ : Face m) ⊆ s := by
          intro sub
          have bound := Finset.card_le_card sub
          have inside := Finset.card_le_card (Finset.subset_univ t)
          rw [Finset.card_univ,Fintype.card_fin] at bound inside
          have sz := degree s hs
          omega
        obtain ⟨v,_,vs⟩ := Finset.not_subset.mp outside
        obtain ⟨r,hr,vr⟩ := covers v
        have sr : s≠r := by rintro rfl; exact vs vr
        have order := removable_at_equality_of_nonprivate degree eq hr hs sr other
        exact extend_of_removable_small_cover hX hd ac a degree budget order unused cover

/-- Counting bad physical cofaces instead of giving a ridge cover: choose one
actually missing ridge in each coface. Equality in the codimension bound is allowed. -/
theorem registered_extension_of_few_bad_cofaces {X : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (verts : ∀ v : Fin m, {v} ∈ X)
    (ac : Acyclic X)
    (few : (Finset.univ.filter (fun t : Face m => t.card=n+1 ∧
      3 ≤ (absent X n t).card)).card ≤ m-n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  classical
  let B := Finset.univ.filter (fun t : Face m => t.card=n+1 ∧ 3 ≤ (absent X n t).card)
  have witness (t : Face m) (ht : t ∈ B) : (absent X n t).Nonempty := by
    have big := (Finset.mem_filter.mp ht).2.2
    exact Finset.card_pos.mp (by omega)
  let pick (t : Face m) : Face m := if h : t ∈ B then (witness t h).choose else ∅
  have present (t : Face m) (ht : t ∈ B) : pick t ∈ absent X n t := by
    simpa only [pick,dif_pos ht] using (witness t ht).choose_spec
  let R := B.image pick
  have info (r : Face m) (hr : r ∈ R) : r.card=n ∧ r ∉ X := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(Finset.mem_filter.mp (present t ht)).2.1,(Finset.mem_filter.mp (present t ht)).2.2.1⟩
  apply registered_extension_of_bounded_cover hn hX hd verts ac (R:=R)
    (fun r hr => (info r hr).1) ((Finset.card_image_le).trans few)
  · intro r hr v _ old
    obtain ⟨sz,missing⟩ := info r hr
    exact missing (hX.2 _ old r (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _))
  · intro t sz bad
    have ht : t ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz,bad⟩
    exact ⟨pick t,Finset.mem_image.mpr ⟨t,ht,rfl⟩,(Finset.mem_filter.mp (present t ht)).2.2.2⟩

end W112.CoverBound
