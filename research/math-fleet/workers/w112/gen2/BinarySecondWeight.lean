import SecondWeightInterface

namespace W112.BinarySecondWeight
open W112.SecondWeight

/-- Toggling a physical ridge toggles exactly its cofaces. -/
def toggle {α : Type*} [DecidableEq α] (s : Finset α) (x : α) : Finset α :=
  if x ∈ s then s.erase x else insert x s

theorem toggle_degree {m n : ℕ} (W : Family m) (hW : ∀ s ∈ W, s.card = n)
    (r : Face m) (hr : r.card = n) : ∀ s ∈ toggle W r, s.card = n := by
  classical
  by_cases hw : r ∈ W
  · rw [toggle, if_pos hw]
    intro s hs
    exact hW s (Finset.mem_erase.mp hs).2
  · rw [toggle, if_neg hw]
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hr
    · exact hW s hs

theorem toggle_cofaces {m n : ℕ} (W : Family m) (r : Face m) :
    W112.oddCofaces n (toggle W r) =
      (W112.oddCofaces n W \ star n r) ∪ (star n r \ W112.oddCofaces n W) := by
  classical
  ext t
  simp only [W112.oddCofaces, star, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_sdiff]
  by_cases hcard : t.card = n+1
  · simp only [hcard, true_and]
    let E := W.filter (fun s => s ⊆ t)
    by_cases hw : r ∈ W
    · rw [toggle, if_pos hw]
      have he : (W.erase r).filter (fun s => s ⊆ t) = E.erase r := by
        ext s; simp [E, and_assoc, and_left_comm, and_comm]
      rw [he]
      by_cases hr : r ⊆ t
      · have hm : r ∈ E := Finset.mem_filter.mpr ⟨hw,hr⟩
        have hp := Finset.card_pos.mpr ⟨r,hm⟩
        rw [Finset.card_erase_of_mem hm]
        change (E.card-1)%2 = 1 ↔ E.card%2=1 ∧ ¬r⊆t ∨ r⊆t ∧ ¬E.card%2=1
        simp only [hr, not_true_eq_false, and_false, false_or, true_and]
        omega
      · have hn : r ∉ E := fun x => hr (Finset.mem_filter.mp x).2
        rw [Finset.erase_eq_of_notMem hn]
        simp [E,hr]
    · rw [toggle, if_neg hw]
      by_cases hr : r ⊆ t
      · have he : (insert r W).filter (fun s => s ⊆ t) = insert r E := by
          ext s
          by_cases hs : s = r
          · subst s; simp [hr]
          · simp [E, hs]
        have hn : r ∉ E := fun x => hw (Finset.mem_filter.mp x).1
        rw [he,Finset.card_insert_of_notMem hn]
        change (E.card+1)%2 = 1 ↔ E.card%2=1 ∧ ¬r⊆t ∨ r⊆t ∧ ¬E.card%2=1
        simp only [hr, not_true_eq_false, and_false, false_or, true_and]
        omega
      · have he : (insert r W).filter (fun s => s ⊆ t) = E := by
          ext s
          by_cases hs : s = r
          · subst s; simp [E,hr]
          · simp [E,hs]
        rw [he]
        simp [E,hr]
  · simp [hcard]

/-- If two different ridges occur in a common top face, their union is that face. -/
theorem union_eq_common {m n : ℕ} {r s t : Face m} (hr : r.card=n) (hs : s.card=n)
    (hne : r ≠ s) (ht : t.card=n+1) (hrt : r ⊆ t) (hst : s ⊆ t) : r ∪ s = t := by
  have hh : r ⊂ r ∪ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left, ?_⟩
    intro he
    have hsr : s ⊆ r := he.symm ▸ (Finset.subset_union_right : s ⊆ r ∪ s)
    exact hne (Finset.eq_of_subset_of_card_le hsr (by omega)).symm
  exact Finset.eq_of_subset_of_card_le (Finset.union_subset hrt hst) (by
    have := Finset.card_lt_card hh
    omega)

/-- The size of a physical ridge star includes exactly one face for each outside vertex. -/
theorem card_star {m n : ℕ} (r : Face m) (hr : r.card=n) : (star n r).card=m-n := by
  classical
  let V := (Finset.univ : Finset (Fin m)) \ r
  have he : star n r = V.image (fun w => insert w r) := by
    ext t
    constructor
    · intro h
      obtain ⟨ht,hrt⟩ := (Finset.mem_filter.mp h).2
      have lone : (t \ r).card=1 := by rw [Finset.card_sdiff_of_subset hrt,ht,hr]; omega
      obtain ⟨v,hv⟩ := Finset.card_eq_one.mp lone
      have hm : v ∈ t \ r := hv ▸ Finset.mem_singleton_self _
      obtain ⟨hvt,hvr⟩ := Finset.mem_sdiff.mp hm
      refine Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hvr⟩,?_⟩
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hvt hrt)
      rw [Finset.card_insert_of_notMem hvr,hr,ht]
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      have hn := (Finset.mem_sdiff.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem hn,hr],
        Finset.subset_insert _ _⟩
  rw [he, Finset.card_image_of_injOn]
  · change (Finset.univ \ r).card=m-n
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hr]
  · intro a ha b _ h
    have hb : a ∈ insert b r := h ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hb).resolve_right (Finset.mem_sdiff.mp ha).2

end W112.BinarySecondWeight
