import OMAStatements.S_erdos_132

namespace Erdos132.ScarceColourCover

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev spectrum (A : Finset Plane) := A.offDiag.image (fun e => dist e.1 e.2)

private noncomputable def edges (A : Finset Plane) (d : ℝ) :=
  A.offDiag.filter (fun e => dist e.1 e.2 = d)

private theorem flipped {A : Finset Plane} {d : ℝ} {x y : Plane} (h : (x,y) ∈ edges A d) :
    (y,x) ∈ edges A d := by
  obtain ⟨hxy,hval⟩ := mem_filter.mp h
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,ne.symm⟩,(dist_comm y x).trans hval⟩

private noncomputable def rank (A : Finset Plane) (v : Plane) (x : Plane) : ℕ :=
  if x=v then 0 else if h : x∈A then (Fintype.equivFin A ⟨x,h⟩).val + 1 else 1

private theorem rank_inj (A : Finset Plane) (v : Plane) {x y : Plane} (hx : x∈A) (hy : y∈A)
    (h : rank A v x = rank A v y) : x=y := by
  classical
  by_cases xv : x=v <;> by_cases yv : y=v
  · exact xv.trans yv.symm
  · simp [rank,xv,yv,hy] at h
  · simp [rank,xv,yv,hx] at h
  · simp only [rank,if_neg xv,if_neg yv,dif_pos hx,dif_pos hy,Nat.add_right_cancel_iff] at h
    exact congrArg Subtype.val ((Fintype.equivFin A).injective (Fin.ext h))

private noncomputable def forward (A : Finset Plane) (v : Plane) (d : ℝ) :=
  (edges A d).filter (fun p => rank A v p.1 < rank A v p.2)

private theorem split (A : Finset Plane) (v : Plane) (d : ℝ) :
    forward A v d ∪ (forward A v d).image Prod.swap = edges A d := by
  classical
  ext ⟨x,y⟩
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨⟨u,w⟩,hf,e⟩ := mem_image.mp h
      change (w,u) = (x,y) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact flipped (mem_filter.mp hf).1
  · intro h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp (mem_filter.mp h).1
    by_cases smaller : rank A v x < rank A v y
    · exact mem_union_left _ (mem_filter.mpr ⟨h,smaller⟩)
    · have diff : rank A v x ≠ rank A v y := fun eq => ne (rank_inj A v hx hy eq)
      have reversed : rank A v y < rank A v x := by omega
      exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨flipped h,reversed⟩,rfl⟩)

private theorem forward_disjoint (A : Finset Plane) (v : Plane) (d : ℝ) :
    Disjoint (forward A v d) ((forward A v d).image Prod.swap) := by
  classical
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hl hr
  obtain ⟨⟨u,w⟩,hf,e⟩ := mem_image.mp hr
  change (w,u)=(x,y) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact (not_lt_of_gt (mem_filter.mp hl).2) (mem_filter.mp hf).2

private theorem forward_count (A : Finset Plane) (v : Plane) (d : ℝ) :
    (forward A v d).card = pairMultiplicity A d := by
  classical
  have dis := forward_disjoint A v d
  have both := congrArg Finset.card (split A v d)
  rw [card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective] at both
  change _ = (edges A d).card/2
  omega

/-- Choose one orientation of each unordered pair of a fixed length.
The forward and reverse sets are disjoint and together are exactly the
complete directed distance class. -/
theorem orient (A : Finset Plane) (d : ℝ) :
    ∃ F : Finset (Plane × Plane), F.card = pairMultiplicity A d ∧
      Disjoint F (F.image Prod.swap) ∧
      F ∪ F.image Prod.swap = A.offDiag.filter (fun p => dist p.1 p.2 = d) :=
  ⟨forward A 0 d,forward_count A 0 d,forward_disjoint A 0 d,split A 0 d⟩

/-- Delete no more than one site per unordered pair of a prescribed length.
If two of its edges meet at the chosen pivot, their deletion saves one site. -/
theorem cover (A : Finset Plane) (d : ℝ) (v : Plane) :
    ∃ C ⊆ A, C.card ≤ pairMultiplicity A d ∧ d ∉ spectrum (A \ C) ∧
      ((∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ v ∈ A ∧ v ≠ x ∧ v ≠ y ∧ dist v x = d ∧ dist v y = d) →
       C.card < pairMultiplicity A d) := by
  classical
  let F := forward A v d
  let C := F.image Prod.fst
  have fc : F.card = pairMultiplicity A d := forward_count A v d
  have sub : C ⊆ A := by
    intro x hx
    obtain ⟨⟨z,w⟩,h,rfl⟩ := mem_image.mp hx
    exact (mem_offDiag.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have card : C.card ≤ F.card := card_image_le
  refine ⟨C,sub,card.trans_eq fc,?_,?_⟩
  · intro hd
    obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.mp hd
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
    obtain ⟨xa,xc⟩ := mem_sdiff.mp hx
    obtain ⟨ya,yc⟩ := mem_sdiff.mp hy
    have original : (x,y) ∈ edges A d := mem_filter.mpr ⟨mem_offDiag.mpr ⟨xa,ya,ne⟩,he⟩
    rw [← split A v d] at original
    rcases mem_union.mp original with h|h
    · exact xc (mem_image.mpr ⟨(x,y),h,rfl⟩)
    · obtain ⟨⟨z,w⟩,hf,e⟩ := mem_image.mp h
      change (w,z)=(x,y) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact yc (mem_image.mpr ⟨_,hf,rfl⟩)
  · rintro ⟨x,hx,y,hy,ne,hv,vx,vy,dx,dy⟩
    have begins {z : Plane} (hz : z ∈ A) (diff : v ≠ z) (distEq : dist v z=d) : (v,z) ∈ F := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hv,hz,diff⟩,distEq⟩,?_⟩
      simp [rank,diff.symm,hz]
    have less : C.card < F.card := by
      by_contra! h
      have eq := Nat.le_antisymm card h
      have inj : Set.InjOn Prod.fst (F : Set (Plane × Plane)) := card_image_iff.mp eq
      have pair : (v,x)=(v,y) := inj (begins hx vx dx) (begins hy vy dy) rfl
      exact ne (congrArg Prod.snd pair)
    exact less.trans_eq fc

theorem ten_core_of_cover {A C : Finset Plane} {d : ℝ} (size : A.card=13)
    (few : (spectrum A).card≤7) (has : d∈spectrum A) (sub : C⊆A)
    (small : C.card≤3) (free : d∉spectrum (A \ C)) :
    ∃ B ⊆ A, B.card=10 ∧ (spectrum B).card≤6 := by
  classical
  have partition := card_sdiff_add_card_eq_card sub
  obtain ⟨B,hB,ten⟩ := exists_subset_card_eq (s := A \ C) (n := 10) (by omega)
  have inside : B⊆A := hB.trans sdiff_subset
  have spec : spectrum B ⊆ (spectrum A).erase d := by
    intro t ht
    obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp ht
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨inside hx,inside hy,ne⟩,e⟩⟩
    rintro rfl
    exact free (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hB hx,hB hy,ne⟩,e⟩)
  have bound := card_le_card spec
  rw [card_erase_of_mem has] at bound
  exact ⟨B,inside,ten,by omega⟩


theorem ten_core_of_scarce {A : Finset Plane} {d : ℝ} (size : A.card=13)
    (few : (spectrum A).card≤7) (has : d∈spectrum A) (small : pairMultiplicity A d≤3) :
    ∃ B ⊆ A, B.card=10 ∧ (spectrum B).card≤6 := by
  obtain ⟨C,sub,bound,free,_⟩ := cover A d 0
  exact ten_core_of_cover size few has sub (bound.trans small) free

theorem ten_core_of_incident {A : Finset Plane} {d : ℝ} {v x y : Plane}
    (size : A.card=13) (few : (spectrum A).card≤7) (has : d∈spectrum A)
    (small : pairMultiplicity A d≤4) (hv : v∈A) (hx : x∈A) (hy : y∈A)
    (xy : x≠y) (vx : v≠x) (vy : v≠y) (dx : dist v x=d) (dy : dist v y=d) :
    ∃ B ⊆ A, B.card=10 ∧ (spectrum B).card≤6 := by
  obtain ⟨C,sub,_,free,save⟩ := cover A d v
  have strict := save ⟨x,hx,y,hy,xy,hv,vx,vy,dx,dy⟩
  exact ten_core_of_cover size few has sub (by omega) free

end Erdos132.ScarceColourCover
#print axioms Erdos132.ScarceColourCover.orient
#print axioms Erdos132.ScarceColourCover.cover
#print axioms Erdos132.ScarceColourCover.ten_core_of_cover
#print axioms Erdos132.ScarceColourCover.ten_core_of_scarce
#print axioms Erdos132.ScarceColourCover.ten_core_of_incident
