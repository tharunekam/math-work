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
      have hm : v ∈ t \ r := by rw [hv]; exact Finset.mem_singleton_self _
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


private theorem xor_count {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((A \ B) ∪ (B \ A)).card + 2*(A ∩ B).card = A.card+B.card := by
  have dis : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ h k =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hb
  rw [Finset.card_union_of_disjoint dis]
  omega

private theorem xor_cancel {α : Type*} [DecidableEq α] (A B : Finset α) :
    let C := (A \ B) ∪ (B \ A)
    A = (B \ C) ∪ (C \ B) := by
  dsimp only
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- A ridge missing at most one of its odd cofaces determines the first or
second support shape. The two-star case includes the exact weight. -/
theorem shape_of_near_star {m n : ℕ} (hk : 3 ≤ m-n) (W : Family m)
    (deg : ∀ s ∈ W, s.card=n) (hn : (W112.oddCofaces n W).Nonempty)
    (small : (W112.oddCofaces n W).card ≤ 2*(m-n)-2)
    (r : Face m) (hr : r.card=n)
    (near : m-n-1 ≤ (W112.oddCofaces n W ∩ star n r).card) :
    (∃ s : Face m, s.card=n ∧ W112.oddCofaces n W=star n s) ∨
    ∃ s t : Face m, s.card=n ∧ t.card=n ∧ s≠t ∧ (s ∪ t).card=n+1 ∧
      (W112.oddCofaces n W).card=2*(m-n)-2 ∧
      W112.oddCofaces n W=((star n s \ star n t) ∪ (star n t \ star n s)) := by
  classical
  let O := W112.oddCofaces n W
  let P := W112.oddCofaces n (toggle W r)
  have cancel : O=(star n r \ P) ∪ (P \ star n r) := by
    change O=(star n r \ W112.oddCofaces n (toggle W r)) ∪
      (W112.oddCofaces n (toggle W r) \ star n r)
    rw [toggle_cofaces]
    exact xor_cancel O (star n r)
  by_cases emp : P=∅
  · left; refine ⟨r,hr,?_⟩; simpa only [emp,Finset.sdiff_empty,Finset.empty_sdiff,
      Finset.union_empty] using cancel
  have hxor : P.card+2*(O ∩ star n r).card=O.card+(m-n) := by
    change (W112.oddCofaces n (toggle W r)).card+_= _
    rw [toggle_cofaces,←card_star r hr]
    exact xor_count O (star n r)
  change m-n-1 ≤ (O ∩ star n r).card at near
  change O.card ≤ 2*(m-n)-2 at small
  have low := W112.oddCofaceCount (toggle W r) (toggle_degree W deg r hr)
    (Finset.nonempty_iff_ne_empty.mpr emp)
  change m-n ≤ P.card at low
  have eq : P.card=m-n := by omega
  obtain ⟨s,hs,hstar⟩ := W112.oddCofaceMinimumStar (toggle W r) (toggle_degree W deg r hr)
    (by omega : 2 ≤ m-n) eq
  change P=star n s at hstar
  rw [hstar] at cancel
  have hrs : r ≠ s := by
    rintro rfl
    have empty : O=∅ := by simpa using cancel
    exact hn.ne_empty empty
  have count := xor_count (star n r) (star n s)
  rw [←cancel,card_star r hr,card_star s hs] at count
  have pos : 0 < (star n r ∩ star n s).card := by omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp pos
  obtain ⟨htr,hts⟩ := Finset.mem_inter.mp ht
  obtain ⟨htc,hrt⟩ := (Finset.mem_filter.mp htr).2
  have hst := (Finset.mem_filter.mp hts).2.2
  have hu := union_eq_common hr hs hrs htc hrt hst
  have only : star n r ∩ star n s = {t} := by
    ext u
    constructor
    · intro h
      obtain ⟨hur,hus⟩ := Finset.mem_inter.mp h
      obtain ⟨huc,hru⟩ := (Finset.mem_filter.mp hur).2
      have hsu := (Finset.mem_filter.mp hus).2.2
      exact Finset.mem_singleton.mpr ((union_eq_common hr hs hrs huc hru hsu).symm.trans hu)
    · intro h
      simpa only [Finset.mem_singleton.mp h] using ht
  rw [only,Finset.card_singleton] at count
  exact Or.inr ⟨r,s,hr,hs,hrs,by rw [hu,htc],by omega,cancel⟩

end W112.BinarySecondWeight
