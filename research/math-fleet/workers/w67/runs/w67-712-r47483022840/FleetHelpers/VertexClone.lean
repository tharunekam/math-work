import Mathlib

namespace FleetHelpers.VertexClone

variable {V : Type*} [DecidableEq V]

def keep (e : Finset V) : Finset (Option V) := e.image some

def duplicate (v : V) (e : Finset V) : Finset (Option V) :=
  insert none (keep (e.erase v))

def clone (F : Finset (Finset V)) (v : V) : Finset (Finset (Option V)) :=
  F.image keep ∪ (F.filter (v ∈ ·)).image (duplicate v)

def project (v : V) (z : Option V) : V := z.getD v

theorem keep_image (v : V) (e : Finset V) :
    (keep e).image (project v) = e := by
  ext x
  simp [keep, project, Finset.mem_image]

theorem duplicate_image (v : V) (e : Finset V) (h : v ∈ e) :
    (duplicate v e).image (project v) = e := by
  rw [duplicate, Finset.image_insert, keep_image]
  exact Finset.insert_erase h

theorem projection_mem {F : Finset (Finset V)} {v : V} {e : Finset (Option V)}
    (h : e ∈ clone F v) : e.image (project v) ∈ F := by
  rcases Finset.mem_union.mp h with a | b
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp a
    simpa [keep_image] using ht
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp b
    have h' := Finset.mem_filter.mp ht
    simpa [duplicate_image _ _ h'.2] using h'.1

theorem clone_card (F : Finset (Finset V)) (v : V) :
    (clone F v).card = F.card + (F.filter (v ∈ ·)).card := by
  have dis : Disjoint (F.image keep) ((F.filter (v ∈ ·)).image (duplicate v)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hy
    have hn : none ∈ keep e := hf ▸ Finset.mem_insert_self _ _
    simp [keep] at hn
  rw [clone, Finset.card_union_of_disjoint dis]
  congr 1
  · apply Finset.card_image_of_injOn
    intro e _ f _ h
    simpa only [keep_image] using congrArg (Finset.image (project v)) h
  · apply Finset.card_image_of_injOn
    intro e he f hf h
    simpa only [duplicate_image v e (Finset.mem_filter.mp he).2,
      duplicate_image v f (Finset.mem_filter.mp hf).2] using congrArg (Finset.image (project v)) h

theorem uncovered {F : Finset (Finset V)} {v : V} {e : Finset (Option V)}
    (h : e ∈ clone F v) : ¬(none ∈ e ∧ some v ∈ e) := by
  rcases Finset.mem_union.mp h with a | b
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp a
    simp [keep]
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp b
    simp [duplicate, keep]

def tetraFree (F : Finset (Finset V)) : Prop :=
  ∀ a b c d : V, ¬({a,b,c} ∈ F ∧ {a,b,d} ∈ F ∧ {a,c,d} ∈ F ∧ {b,c,d} ∈ F)

theorem clone_tetraFree {F : Finset (Finset V)} (h : tetraFree F) (v : V) :
    tetraFree (clone F v) := by
  intro a b c d four
  apply h (project v a) (project v b) (project v c) (project v d)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four
  exact ⟨by simpa using projection_mem h₁, by simpa using projection_mem h₂,
    by simpa using projection_mem h₃, by simpa using projection_mem h₄⟩

theorem clone_three_uniform {F : Finset (Finset V)} (u : ∀ e ∈ F, e.card = 3) (v : V) :
    ∀ e ∈ clone F v, e.card = 3 := by
  intro e he
  rcases Finset.mem_union.mp he with a | b
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp a
    simpa [keep, Finset.card_image_of_injective _ (Option.some_injective V)] using u t ht
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp b
    have hh := Finset.mem_filter.mp ht
    have hn : none ∉ keep (t.erase v) := by simp [keep]
    rw [duplicate, Finset.card_insert_of_notMem hn, keep,
      Finset.card_image_of_injective _ (Option.some_injective V), Finset.card_erase_of_mem hh.2, u t hh.1]

end FleetHelpers.VertexClone
