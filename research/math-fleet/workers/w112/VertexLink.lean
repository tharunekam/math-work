import VertexExtension

/-!
# Inheriting acyclicity in a vertex link

The deletion and link live on the original finite type with the distinguished
vertex excluded from their faces. This keeps the orientation of every face.
-/

namespace W112.Vertex

open OMA.S_mo_364725
open W01MO364725.Gluing

variable {m : ℕ}

def deletion (a : Fin m) (X : Family m) : Family m :=
  X.filter fun s => a ∉ s

def vertexLink (a : Fin m) (X : Family m) : Family m :=
  (deletion a X).filter fun s => insert a s ∈ X

@[simp] theorem mem_deletion {a : Fin m} {X : Family m} {s : Face m} :
    s ∈ deletion a X ↔ s ∈ X ∧ a ∉ s := Finset.mem_filter

@[simp] theorem mem_vertexLink {a : Fin m} {X : Family m} {s : Face m} :
    s ∈ vertexLink a X ↔ s ∈ X ∧ a ∉ s ∧ insert a s ∈ X := by
  simp [vertexLink, and_assoc]

theorem deletion_complex {a : Fin m} {X : Family m} (hX : IsComplex X) :
    IsComplex (deletion a X) := by
  refine ⟨fun _ hs => hX.1 _ (mem_deletion.mp hs).1, ?_⟩
  intro s hs t ht hts
  obtain ⟨hx, ha⟩ := mem_deletion.mp hs
  exact mem_deletion.mpr ⟨hX.2 _ hx _ ht hts, fun hat => ha (hts hat)⟩

theorem link_complex {a : Fin m} {X : Family m} (hX : IsComplex X) :
    IsComplex (vertexLink a X) := by
  refine ⟨fun _ hs => hX.1 _ (mem_vertexLink.mp hs).1, ?_⟩
  intro s hs t ht hts
  obtain ⟨hx, ha, hax⟩ := mem_vertexLink.mp hs
  exact mem_vertexLink.mpr ⟨hX.2 _ hx _ ht hts, fun hat => ha (hts hat),
    hX.2 _ hax _ ⟨a, Finset.mem_insert_self _ _⟩ (Finset.insert_subset_insert a hts)⟩

theorem deletion_union_cone_link (a : Fin m) {X : Family m}
    (hX : IsComplex X) (haX : {a} ∈ X) :
    deletion a X ∪ vertexCone a (vertexLink a X) = X := by
  classical
  ext s
  constructor
  · intro hs
    rcases Finset.mem_union.mp hs with hd | hc
    · exact (mem_deletion.mp hd).1
    · obtain ⟨hne, he⟩ := mem_vertexCone.mp hc
      by_cases ha : a ∈ s
      · rcases he with hempty | hlink
        · have h := Finset.insert_erase ha
          rw [hempty] at h
          simpa [← h] using haX
        · have h := (mem_vertexLink.mp hlink).2.2
          rwa [Finset.insert_erase ha] at h
      · rw [Finset.erase_eq_of_notMem ha] at he
        exact (mem_vertexLink.mp (he.resolve_left hne.ne_empty)).1
  · intro hs
    by_cases ha : a ∈ s
    · apply Finset.mem_union_right
      apply mem_vertexCone.mpr
      refine ⟨hX.1 _ hs, ?_⟩
      by_cases he : s.erase a = ∅
      · exact Or.inl he
      · apply Or.inr
        apply mem_vertexLink.mpr
        exact ⟨hX.2 _ hs _ (Finset.nonempty_iff_ne_empty.mpr he) (Finset.erase_subset _ _),
          Finset.notMem_erase a s, by simpa [Finset.insert_erase ha] using hs⟩
    · exact Finset.mem_union_left _ (mem_deletion.mpr ⟨hs, ha⟩)

/-- An acyclic deletion in an acyclic complex has an integrally acyclic link. -/
theorem link_acyclic_of_deletion (a : Fin m) {X : Family m} (hX : IsComplex X)
    (haX : {a} ∈ X) (acycX : Acyclic X) (acycD : Acyclic (deletion a X)) :
    Acyclic (vertexLink a X) := by
  let L := vertexLink a X
  let D := deletion a X
  have hL : IsComplex L := link_complex hX
  have hD : IsComplex D := deletion_complex hX
  have hLD : L ⊆ D := by
    intro s hs
    obtain ⟨hx, ha, _⟩ := mem_vertexLink.mp hs
    exact mem_deletion.mpr ⟨hx, ha⟩
  have hi : D ∩ vertexCone a L = L :=
    deletion_inter_cone hL hLD (fun _ hs => (mem_deletion.mp hs).2)
  have hu : D ∪ vertexCone a L = X := deletion_union_cone_link a hX haX
  have hint := acyclic_inter_of_union hD (cone_complex hL) acycD (cone_acyclic a L)
    (show Acyclic (D ∪ vertexCone a L) from hu.symm ▸ acycX)
  change Acyclic L
  simpa only [hi] using hint

end W112.Vertex
