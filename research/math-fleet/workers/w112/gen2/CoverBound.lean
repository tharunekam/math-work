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

noncomputable def uncoveredBad (X P : Family m) (n : ℕ) : Family m := by
  classical
  exact Finset.univ.filter (fun t : Face m => t.card=n+1 ∧ 3 ≤ (absent X n t).card ∧ avoids P t)

/-- An arbitrary family of unused marked ridges can cover part of the bad
cofaces. One additional mark for each uncovered coface suffices. -/
theorem extend_of_partial_cover {X P : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (verts : ∀ v : Fin m, {v} ∈ X)
    (ac : Acyclic X) (degree : ∀ r ∈ P, r.card=n)
    (unused : ∀ r ∈ P, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (few : P.card+(uncoveredBad X P n).card ≤ m-n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  classical
  let B := Finset.univ.filter (fun t : Face m => t.card=n+1 ∧ 3 ≤ (absent X n t).card ∧ avoids P t)
  have witness (t : Face m) (ht : t ∈ B) : (absent X n t).Nonempty := by
    have big := (Finset.mem_filter.mp ht).2.2.1
    exact Finset.card_pos.mp (by omega)
  let pick (t : Face m) : Face m := if h : t ∈ B then (witness t h).choose else ∅
  have present (t : Face m) (ht : t ∈ B) : pick t ∈ absent X n t := by
    simpa only [pick,dif_pos ht] using (witness t ht).choose_spec
  let R := B.image pick
  have info (r : Face m) (hr : r ∈ R) : r.card=n ∧ r ∉ X := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(Finset.mem_filter.mp (present t ht)).2.1,(Finset.mem_filter.mp (present t ht)).2.2.1⟩
  have cardR : R.card ≤ B.card := Finset.card_image_le
  apply registered_extension_of_bounded_cover hn hX hd verts ac (R:=P ∪ R)
  · intro r hr
    exact (Finset.mem_union.mp hr).elim (degree r) (fun h => (info r h).1)
  · exact (Finset.card_union_le P R).trans ((Nat.add_le_add_left cardR P.card).trans few)
  · intro r hr v off old
    rcases Finset.mem_union.mp hr with prev | new
    · exact unused r prev v off old
    · obtain ⟨sz,missing⟩ := info r new
      exact missing (hX.2 _ old r (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _))
  · intro t sz bad
    by_cases covered : ∃ r ∈ P, r ⊆ t
    · obtain ⟨r,hr,sub⟩ := covered
      exact ⟨r,Finset.mem_union_left _ hr,sub⟩
    · have ht : t ∈ B := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,sz,bad,fun r hr sub => covered ⟨r,hr,sub⟩⟩
      exact ⟨pick t,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩),
        (Finset.mem_filter.mp (present t ht)).2.2.2⟩

/-- Counting bad physical cofaces without supplying any ridge cover. -/
theorem registered_extension_of_few_bad_cofaces {X : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (verts : ∀ v : Fin m, {v} ∈ X)
    (ac : Acyclic X)
    (few : (Finset.univ.filter (fun t : Face m => t.card=n+1 ∧
      3 ≤ (absent X n t).card)).card ≤ m-n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  apply extend_of_partial_cover hn hX hd verts ac (P:=∅) (by simp) (by simp)
  simpa [uncoveredBad,avoids] using few

/-- A complete star of bad cofaces saves k−1 marks, where k=m−n. Hence
2k−1 bad cofaces are allowed in the complete-star branch. -/
theorem extend_of_full_bad_star {X : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (verts : ∀ v : Fin m, {v} ∈ X)
    (ac : Acyclic X) (r : Face m) (dr : r.card=n)
    (star : ∀ v : Fin m, v ∉ r → 3 ≤ (absent X n (insert v r)).card)
    (few : (Finset.univ.filter (fun t : Face m => t.card=n+1 ∧
      3 ≤ (absent X n t).card)).card ≤ 2*(m-n)-1) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  classical
  let D := Finset.univ.filter (fun t : Face m => t.card=n+1 ∧ 3 ≤ (absent X n t).card)
  let A := rᶜ.image (fun v => insert v r)
  let B := Finset.univ.filter (fun t : Face m => t.card=n+1 ∧
    3 ≤ (absent X n t).card ∧ avoids {r} t)
  have count : A.card=m-n := (card_enlargements r).trans (by rw [dr])
  have disjoint : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro t ha hb
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hb).2.2.2 r (Finset.mem_singleton_self r) (Finset.subset_insert _ _)
  have sub : A ∪ B ⊆ D := by
    intro t ht
    rcases Finset.mem_union.mp ht with ha | hb
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      have off := Finset.mem_compl.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem off,dr],star v off⟩
    · obtain ⟨size,bad,_⟩ := (Finset.mem_filter.mp hb).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,size,bad⟩
  have total := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disjoint,count] at total
  obtain ⟨t,_,ts⟩ := hd.1
  have room := Finset.card_le_card (Finset.subset_univ t)
  rw [Finset.card_univ,Fintype.card_fin] at room
  apply extend_of_partial_cover hn hX hd verts ac (P:={r})
  · intro q h
    have eq := Finset.mem_singleton.mp h
    rw [eq]
    exact dr
  · intro q h v off old
    have eq := Finset.mem_singleton.mp h
    subst q
    have big := star v off
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0<(absent X n (insert v r)).card)
    obtain ⟨size,missing,st⟩ := (Finset.mem_filter.mp hs).2
    exact missing (hX.2 _ old s (Finset.card_pos.mp (by omega)) st)
  · change D.card ≤ 2*(m-n)-1 at few
    change ({r} : Family m).card+B.card ≤ m-n
    rw [Finset.card_singleton]
    omega

end W112.CoverBound
