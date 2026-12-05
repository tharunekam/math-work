import OrderedCover

/-! Explicit connected exterior graphs and pivot choices in the central-ridge
borderline pattern of a minimal unused cover. -/
namespace W112.CentralCover

open OMA.S_mo_364725 W112.RelativeChains W112.CoverProjection W112.ExteriorCut W112.OrderedCover

variable {m n p : ℕ}

/-- A central ridge plus a family obtained by replacing one central vertex with
a private exterior vertex has a physical pivot order, central ridge first. -/
theorem central_order (R : Family m) (Y : Face m) (ne : R.Nonempty)
    (x y : ↥R → Fin m) (injective : Function.Injective x)
    (off : ∀ i, x i ∉ Y) (inside : ∀ i, y i ∈ Y)
    (shape : ∀ i : ↥R, i.1=insert (x i) (Y.erase (y i)))
    (variation : ∀ i, ∃ j, y j ≠ y i) : PivotOrder (insert Y R) := by
  classical
  have oldx (i : ↥R) : x i ∈ i.1 := by rw [shape i]; exact Finset.mem_insert_self _ _
  have yx (i j : ↥R) : y i ≠ x j := fun eq => off j (eq ▸ inside i)
  have miss (i : ↥R) : y i ∉ i.1 := by
    rw [shape i]
    intro hm
    exact (Finset.mem_insert.mp hm).elim (yx i i) (fun he => (Finset.mem_erase.mp he).1 rfl)
  have center (i : ↥R) : Y ⊆ insert (y i) i.1 := by
    intro z hz
    by_cases eq : z=y i
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · apply Finset.mem_insert_of_mem
      rw [shape i]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,hz⟩)
  have nox (i j : ↥R) (different : j≠i) : x j ∉ i.1 := by
    rw [shape i]
    intro hm
    exact (Finset.mem_insert.mp hm).elim (fun eq => different (injective eq))
      (fun he => off j (Finset.mem_erase.mp he).2)
  have seen (i j : ↥R) (different : y i ≠ y j) : y i ∈ j.1 := by
    rw [shape j]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨different,inside i⟩)
  have nested (i j : ↥R) (same : y j=y i) : j.1 ⊆ insert (x j) i.1 := by
    rw [shape j,same]
    apply Finset.insert_subset (Finset.mem_insert_self _ _)
    intro z hz
    apply Finset.mem_insert_of_mem
    rw [shape i]
    exact Finset.mem_insert_of_mem hz
  have start : PivotOrder (insert Y ∅) := by
    apply PivotOrder.insert PivotOrder.empty
    · intro v w hv hw
      by_cases eq : v=w
      · subst w
        exact .refl
      · exact Relation.ReflTransGen.refl.tail ⟨eq,hv,hw,by simp⟩
    · obtain ⟨r,hr⟩ := ne
      exact ⟨x ⟨r,hr⟩,off _,by simp⟩
  have build (Q : Family m) (sub : Q ⊆ R) : PivotOrder (insert Y Q) := by
    induction Q using Finset.induction_on with
    | empty => exact start
    | @insert r P fresh ih =>
      have small : P ⊆ R := fun t ht => sub (Finset.mem_insert_of_mem ht)
      let i : ↥R := ⟨r,sub (Finset.mem_insert_self _ _)⟩
      have promote (a : Fin m) (h : Allowed (insert Y P) r a) : a ≠ y i := by
        intro eq
        exact h.2 Y (Finset.mem_insert_self _ _) (by rw [eq]; exact center i)
      have whole (a b : Fin m) (ha : Allowed (insert Y P) r a) (hb : Allowed (insert Y P) r b)
          (ab : a≠b) : GoodEdge (insert Y P) r a b := by
        refine ⟨ab,ha,hb,?_⟩
        have absent : y i ∉ insert b (insert a r) := by
          intro h
          exact (Finset.mem_insert.mp h).elim (promote b hb).symm
            (fun k => (Finset.mem_insert.mp k).elim (promote a ha).symm (miss i))
        intro t ht ts
        rcases Finset.mem_insert.mp ht with eq | old
        · subst t
          exact absent (ts (inside i))
        · let j : ↥R := ⟨t,small old⟩
          have ji : j≠i := by
            intro e
            have tr : t=r := congrArg Subtype.val e
            exact fresh (tr ▸ old)
          by_cases same : y j=y i
          · have xm := ts (oldx j)
            rcases Finset.mem_insert.mp xm with xb | inner
            · exact hb.2 t ht (xb ▸ nested i j same)
            · rcases Finset.mem_insert.mp inner with xa | xr
              · exact ha.2 t ht (xa ▸ nested i j same)
              · exact nox i j ji xr
          · exact absent (ts (seen i j same.symm))
      have joined : Joined (insert Y P) r := by
        intro a b ha hb
        by_cases eq : a=b
        · subst b
          exact .refl
        · exact Relation.ReflTransGen.refl.tail (whole a b ha hb eq)
      obtain ⟨j,distinct⟩ := variation i
      have ji : j≠i := fun e => distinct (congrArg y e)
      have pivot : Allowed (insert Y P) r (x j) := by
        refine ⟨nox i j ji,?_⟩
        have absent : y i ∉ insert (x j) r := fun h => (Finset.mem_insert.mp h).elim (yx i j) (miss i)
        intro t ht ts
        rcases Finset.mem_insert.mp ht with eq | old
        · subst t
          exact absent (ts (inside i))
        · let l : ↥R := ⟨t,small old⟩
          have li : l≠i := by
            intro e
            have tr : t=r := congrArg Subtype.val e
            exact fresh (tr ▸ old)
          by_cases same : y l=y i
          · have xeq := (Finset.mem_insert.mp (ts (oldx l))).resolve_right (nox i l li)
            exact distinct ((congrArg y (injective xeq)).symm.trans same)
          · exact absent (ts (seen i l same.symm))
      have seenOrder := PivotOrder.insert (ih small) joined ⟨x j,pivot⟩
      simpa only [Finset.insert_comm r Y P] using seenOrder
  exact build R Finset.Subset.rfl

/-- In the minimal-cover presentation the central ridge is itself unused, and
the original family still covers every bad top after adjoining it. -/
theorem extend_of_central_presentation {X R : Family m} (hX : IsComplex X)
    (hd : HasDim X (p+2)) (ac : Acyclic X) (ne : R.Nonempty)
    (degree : ∀ r ∈ R, r.card=p+2) (budget : R.card=m-(p+2))
    (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R (p+2)) (Y : Face m)
    (x y : ↥R → Fin m) (injective : Function.Injective x)
    (off : ∀ i, x i ∉ Y) (inside : ∀ i, y i ∈ Y)
    (shape : ∀ i : ↥R, i.1=insert (x i) (Y.erase (y i)))
    (variation : ∀ i, ∃ j, y j≠y i) :
    ∃ Z : Family m, X ⊆ Z ∧ IsComplex Z ∧ HasDim Z (p+2) ∧ Acyclic Z ∧
      ∀ s : Face m, s.card=p+2 → s ∈ Z := by
  classical
  obtain ⟨r,hr⟩ := ne
  let i : ↥R := ⟨r,hr⟩
  have sz : Y.card=p+2 := by
    have xi : x i ∉ Y.erase (y i) := fun h => off i (Finset.mem_erase.mp h).2
    have er := degree i.1 i.2
    rw [shape i,Finset.card_insert_of_notMem xi,Finset.card_erase_of_mem (inside i)] at er
    have pos := Finset.card_pos.mpr ⟨y i,inside i⟩
    omega
  let A : Face m := Finset.univ.image x
  have sub : A ⊆ Finset.univ \ Y := by
    rintro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,off j⟩
  have ae : A=Finset.univ \ Y := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,sz]
    change m-(p+2) ≤ (Finset.univ.image x).card
    rw [Finset.card_image_of_injective _ injective]
    simpa using budget.ge)
  have centralUnused (v : Fin m) (hv : v ∉ Y) : insert v Y ∉ X := by
    have vm : v ∈ A := by rw [ae]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp vm
    have diff : y j ≠ x j := fun eq => off j (eq ▸ inside j)
    have missing : y j ∉ j.1 := by
      rw [shape j]
      intro h
      exact (Finset.mem_insert.mp h).elim diff (fun e => (Finset.mem_erase.mp e).1 rfl)
    have eq : insert (y j) j.1 = insert (x j) Y := by
      rw [shape j,Finset.insert_comm,Finset.insert_erase (inside j)]
    rw [←eq]
    exact unused j.1 j.2 (y j) missing
  apply extend_of_pivot_order hX hd ac (x i) (central_order R Y ⟨r,hr⟩ x y injective off inside shape variation)
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact sz
    · exact degree s hs
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact centralUnused
    · exact unused s hs
  · intro t ts bad
    obtain ⟨s,hs,st⟩ := cover t ts bad
    exact ⟨s,Finset.mem_insert_of_mem hs,st⟩

end W112.CentralCover
