import OMAReductions.R_mo_364725_R2

/-! An eight-vertex original whose graph is complete and whose missing triangles
have no single-ridge extension, together with its actual same-vertex completion. -/
namespace W112.EightVertexWitness

open OMA.S_mo_364725 OMA.R_mo_364725_R2

abbrev Face := Finset (Fin 8)
abbrev Family := Finset Face
abbrev Step := Face × Fin 8

def attach (X : Family) (p : Step) : Family := insert (insert p.2 p.1) (insert p.1 X)

def replay (X : Family) : List Step → Family
  | [] => X
  | s :: ss => replay (attach X s) ss

def valid (X : Family) : List Step → Bool
  | [] => true
  | (e,u) :: ss =>
    decide (e.Nonempty ∧ e ∉ X ∧ u ∉ e ∧ ∀ v ∈ e, (insert u e).erase v ∈ X) &&
      valid (attach X (e,u)) ss

private theorem attach_good {X : Family} {e : Face} {u : Fin 8}
    (cx : IsComplex X) (ax : Acyclic X)
    (good : e.Nonempty ∧ e ∉ X ∧ u ∉ e ∧ ∀ v ∈ e, (insert u e).erase v ∈ X) :
    IsComplex (attach X (e,u)) ∧ Acyclic (attach X (e,u)) := by
  obtain ⟨ne, absent, fresh, facets⟩ := good
  have subclosed {t : Face} (ht : t.Nonempty) (hs : t ⊆ insert u e) :
      t ∈ attach X (e,u) := by
    by_cases a : t = e
    · exact a.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    by_cases b : t = insert u e
    · exact b.symm ▸ Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (old_subface cx facets ht hs a b))
  constructor
  · constructor
    · intro s hs
      rcases Finset.mem_insert.mp hs with eq | rest
      · exact eq.symm ▸ ⟨u, Finset.mem_insert_self _ _⟩
      rcases Finset.mem_insert.mp rest with eq | old
      · exact eq.symm ▸ ne
      · exact cx.1 s old
    · intro s hs t ht sub
      rcases Finset.mem_insert.mp hs with eq | rest
      · exact subclosed ht (eq ▸ sub)
      rcases Finset.mem_insert.mp rest with eq | old
      · change s = e at eq
        rw [eq] at sub
        exact subclosed ht (Finset.Subset.trans sub (Finset.subset_insert _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (cx.2 s old t ht sub))
  · apply acyclic_free_pair cx ax ne absent fresh
    intro s sub card different
    apply old_subface cx facets (Finset.card_pos.mp (card.symm ▸ Finset.card_pos.mpr ne)) sub different
    intro eq
    rw [eq, Finset.card_insert_of_notMem fresh] at card
    omega

theorem replay_preserves {X : Family} {ss : List Step} (cx : IsComplex X)
    (ax : Acyclic X) (h : valid X ss = true) :
    IsComplex (replay X ss) ∧ Acyclic (replay X ss) := by
  induction ss generalizing X with
  | nil => exact ⟨cx, ax⟩
  | cons s tail ih =>
    obtain ⟨e,u⟩ := s
    obtain ⟨good, next⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨c,a⟩ := attach_good cx ax (of_decide_eq_true good)
    exact ih c a next

def start : Family := {{0}}

def steps : List Step := [
    ({7}, 0), ({3}, 7), ({4}, 3), ({6}, 4),
    ({5}, 6), ({1}, 0), ({2}, 1), ({1, 7}, 0),
    ({0, 2}, 1), ({1, 3}, 7), ({4, 7}, 3), ({2, 3}, 1),
    ({0, 4}, 7), ({2, 4}, 0), ({3, 6}, 4), ({1, 6}, 3),
    ({1, 5}, 6), ({0, 5}, 1), ({2, 6}, 4), ({2, 5}, 6),
    ({3, 5}, 2), ({4, 5}, 3), ({0, 3}, 5), ({1, 4}, 5),
    ({0, 6}, 3), ({5, 7}, 1), ({2, 7}, 5), ({6, 7}, 0),
    ({0, 5, 7}, 1)]

def input : Family := replay start steps

def completion : Family := Finset.univ.filter fun s : Face => s.Nonempty ∧ (s.erase 0).card ≤ 3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem start_complex : IsComplex start := by
  unfold IsComplex start
  decide

private theorem start_acyclic : Acyclic start := by
  apply acyclic_cone (0 : Fin 8)
  decide

theorem input_integral_acyclic : IsComplex input ∧ Acyclic input :=
  replay_preserves start_complex start_acyclic (by decide : valid start steps = true)

/-- The graph is complete, 34 triangles are missing and no tetrahedron admits a
single-ridge elementary expansion. -/
theorem input_faces : HasDim input 3 ∧ (∀ a : Fin 8, {a} ∈ input) ∧
    (∀ s : Face, s.card=2 → s ∈ input) ∧
    (Finset.univ.filter (fun s : Face => s.card=3 ∧ s ∉ input)).card=34 ∧
    ∀ s : Face, s.card=4 → (s.filter (fun a => s.erase a ∉ input)).card ≠ 1 := by
  unfold HasDim
  decide

/-- A literal completion on the same eight vertices. -/
theorem registered_completion : input ⊆ completion ∧ IsComplex completion ∧
    HasDim completion 3 ∧ Acyclic completion ∧ ∀ s : Face, s.card=3 → s ∈ completion := by
  have mem (s : Face) : s ∈ completion ↔ s.Nonempty ∧ (s.erase 0).card ≤ 3 := by
    simp [completion]
  have cx : IsComplex completion := by
    refine ⟨fun s hs => ((mem s).mp hs).1, ?_⟩
    intro s hs t ht sub
    apply (mem t).mpr
    refine ⟨ht, le_trans (Finset.card_le_card ?_) ((mem s).mp hs).2⟩
    intro w hw
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, sub (Finset.mem_erase.mp hw).2⟩
  have cone : Acyclic completion := by
    apply acyclic_cone (0 : Fin 8)
    intro s hs
    apply (mem _).mpr
    refine ⟨⟨0, Finset.mem_insert_self _ _⟩, le_trans (Finset.card_le_card ?_) ((mem s).mp hs).2⟩
    intro v hv
    obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_insert.mp hv).resolve_left hne⟩
  refine ⟨by decide, cx, ?_, cone, ?_⟩
  · refine ⟨⟨{0,1,2,3}, by decide, by decide⟩, ?_⟩
    intro s hs
    have size := ((mem s).mp hs).2
    by_cases h : (0 : Fin 8) ∈ s
    · rw [Finset.card_erase_of_mem h] at size
      omega
    · rw [Finset.erase_eq_of_notMem h] at size
      omega
  · intro s hs
    apply (mem s).mpr
    exact ⟨Finset.card_pos.mp (by omega),
      (Finset.card_le_card (Finset.erase_subset _ _)).trans hs.le⟩

end W112.EightVertexWitness
