import FleetHelpers.MaskMembership

namespace FleetHelpers.MaskRenaming

open FleetHelpers.LinkGeometry FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks

private theorem mem_insertNumber (x y : Nat) (l : List Nat) :
    x ∈ insertNumber y l ↔ x = y ∨ x ∈ l := by
  induction l with
  | nil => simp [insertNumber]
  | cons a as ih =>
    by_cases ha : y ≤ a
    · simp [insertNumber,ha]
    · simp [insertNumber,ha,ih,or_left_comm]

private theorem mem_sorted (i : Nat) (l : List Nat) :
    i ∈ l.foldr insertNumber [] ↔ i ∈ l := by
  induction l with
  | nil => simp
  | cons a as ih => simp [mem_insertNumber,ih]

theorem mem_rename (p t : List Nat) (i : Nat) :
    i ∈ rename p t ↔ ∃ j ∈ t, p[j]?.getD 0 = i := by
  rw [rename, mem_sorted, List.mem_map]

private theorem perm_read_lt (n : Nat) (p : List Nat) (hp : p.Perm (List.range (n+1))) (i : Nat) :
    p[i]?.getD 0 < n+1 := by
  cases h : p[i]? with
  | none => simp
  | some v =>
    exact List.mem_range.mp (hp.mem_iff.mp (List.mem_of_getElem? h))

theorem permFn_val (n : Nat) (p : List Nat) (hp : p.Perm (List.range (n+1))) (i : Fin (n+1)) :
    (permFn n p i).val = p[i.val]?.getD 0 := Nat.mod_eq_of_lt (perm_read_lt n p hp i)

theorem triple_labels_lt (n : Nat) {t : List Nat} (ht : t ∈ triples n) (i : Nat) (hi : i ∈ t) :
    i < n := by
  obtain ⟨a,ha,tail⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,last⟩ := List.mem_flatMap.mp tail
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp last
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact List.mem_range.mp ha
  · exact List.mem_range.mp (List.mem_filter.mp hb).1
  · exact List.mem_range.mp (List.mem_filter.mp hc).1

/-- Renaming a dictionary face list gives exactly the image of the corresponding
registered finite vertex set. The permutation is read at genuine bounded labels. -/
theorem image_asEdge (n : Nat) (p t : List Nat) (hp : p.Perm (List.range (n+1)))
    (bounds : ∀ i ∈ t, i < n+1) :
    (asEdge (n+1) t).image (permFn n p) = asEdge (n+1) (rename p t) := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(mem_rename p t _).2 ?_⟩
    exact ⟨i.val,(Finset.mem_filter.mp hi).2,(permFn_val n p hp i).symm⟩
  · intro hy
    obtain ⟨i,hi,eq⟩ := (mem_rename p t y.val).1 (Finset.mem_filter.mp hy).2
    let j : Fin (n+1) := ⟨i,bounds i hi⟩
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩, Fin.ext ?_⟩
    exact (permFn_val n p hp j).trans eq

theorem image_triple (n : Nat) (p t : List Nat) (hp : p.Perm (List.range (n+1)))
    (ht : t ∈ triples (n+1)) :
    (asEdge (n+1) t).image (permFn n p) = asEdge (n+1) (rename p t) :=
  image_asEdge n p t hp (triple_labels_lt _ ht)

#print axioms image_triple
end FleetHelpers.MaskRenaming
