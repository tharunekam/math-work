import ClassifierLift

/-!
# Sheet coordinates over the Petersen projection

This module extracts a simultaneous choice of two sheet names for
each valid label and a symmetric voltage for each disjoint label pair.
No connectivity assumption on the cover is made.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall

abbrev Sheet := ZMod 2
abbrev GroupLabel := Finset Vertex35
abbrev SectionMap := GroupLabel → Sheet → Vertex35
abbrev VoltageMap := GroupLabel → GroupLabel → Sheet

def IsLabel (S P : GroupLabel) : Prop := P ⊆ S ∧ P.card = 2

def Adjacent (S P Q : GroupLabel) : Prop :=
  IsLabel S P ∧ IsLabel S Q ∧ Disjoint P Q

def Sections (R : Matrix35) (S : GroupLabel) (l : SectionMap) : Prop :=
  ∀ P, IsLabel S P → Function.Injective (l P) ∧
    ∀ z, z ∈ fiber R S P ↔ ∃ i, z = l P i

def Voltages (R : Matrix35) (S : GroupLabel) (l : SectionMap) (v : VoltageMap) : Prop :=
  ∀ P Q, Adjacent S P Q → ∀ i j,
    linked (fun z x => R x z) (l P i) (l Q j) ↔ j = i + v P Q

variable {R : Matrix35} {S P Q : GroupLabel} {l : SectionMap} {v : VoltageMap}

theorem sheet_cases : ∀ i : Sheet, i = 0 ∨ i = 1 := by decide

theorem adjacent_swap (ha : Adjacent S P Q) : Adjacent S Q P :=
  ⟨ha.2.1, ha.1, ha.2.2.symm⟩

theorem choose_sections (h : ValidInc 35 R) (hs : Five R S) :
    ∃ l, Sections R S l := by
  classical
  let valid (P : GroupLabel) (f : Sheet → Vertex35) : Prop :=
    IsLabel S P → Function.Injective f ∧ ∀ z, z ∈ fiber R S P ↔ ∃ i, z = f i
  have one (P : GroupLabel) : ∃ f, valid P f := by
    by_cases hp : IsLabel S P
    · obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (fiber_card h hs hp.1 hp.2)
      refine ⟨fun i => if i = 0 then a else b, fun _ => ⟨?_, ?_⟩⟩
      · intro i j heq
        rcases sheet_cases i with rfl | rfl <;> rcases sheet_cases j with rfl | rfl
        · rfl
        · exact (hab (by simpa using heq)).elim
        · exact (hab.symm (by simpa using heq)).elim
        · rfl
      · intro z
        rw [he, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
        · rintro ⟨i, rfl⟩
          rcases sheet_cases i with rfl | rfl <;> simp
    · exact ⟨fun _ => 0, fun bad => (hp bad).elim⟩
  choose l hl using one
  exact ⟨l, hl⟩

theorem section_mem (hl : Sections R S l) (hp : IsLabel S P) (i : Sheet) :
    l P i ∈ fiber R S P := ((hl P hp).2 _).mpr ⟨i, rfl⟩

theorem section_label (hl : Sections R S l) (hp : IsLabel S P) (i : Sheet) :
    label R S (l P i) = P := (mem_filter.mp (section_mem hl hp i)).2

theorem section_transversal (hl : Sections R S l) (hp : IsLabel S P) (i : Sheet) :
    l P i ∈ transversals R S := (mem_filter.mp (section_mem hl hp i)).1

theorem dual_link_rev {z w : Vertex35}
    (hw : linked (fun z x => R x z) z w) : linked (fun z x => R x z) w z := by
  obtain ⟨hne, x, hxz, hxw⟩ := hw
  exact ⟨hne.symm, x, hxw, hxz⟩

theorem sheet_neighbor (h : ValidInc 35 R) (hs : Five R S) (hl : Sections R S l)
    (ha : Adjacent S P Q) (i : Sheet) :
    ∃! j, linked (fun z x => R x z) (l P i) (l Q j) := by
  have hd : Disjoint (label R S (l P i)) Q := by
    rw [section_label hl ha.1 i]
    exact ha.2.2
  obtain ⟨w, ⟨hw, hedge⟩, huniq⟩ := unique_lift h hs
    (section_transversal hl ha.1 i) ha.2.1.1 ha.2.1.2 hd
  obtain ⟨j, rfl⟩ := ((hl Q ha.2.1).2 w).mp hw
  refine ⟨j, hedge, ?_⟩
  intro k hk
  exact (hl Q ha.2.1).1 (huniq _ ⟨section_mem hl ha.2.1 k, hk⟩)

theorem translation_of_injective (f : Sheet → Sheet) (hf : Function.Injective f)
    (i : Sheet) : f i = i + f 0 := by
  rcases sheet_cases i with rfl | rfl
  · rw [zero_add]
  · have hn : f 0 ≠ f 1 := hf.ne (by decide)
    have aux : ∀ a b : Sheet, a ≠ b → b = 1 + a := by decide
    exact aux _ _ hn

theorem choose_voltages (h : ValidInc 35 R) (hs : Five R S)
    (hl : Sections R S l) : ∃ v, Voltages R S l v := by
  classical
  let valid (P Q : GroupLabel) (b : Sheet) : Prop :=
    Adjacent S P Q → ∀ i j, linked (fun z x => R x z) (l P i) (l Q j) ↔ j = i + b
  have one (P Q : GroupLabel) : ∃ b, valid P Q b := by
    by_cases ha : Adjacent S P Q
    · have nb (i : Sheet) := sheet_neighbor h hs hl ha i
      have ex (i : Sheet) := (nb i).exists
      choose f hf using ex
      have inj : Function.Injective f := by
        intro i j hij
        have hed : linked (fun z x => R x z) (l Q (f j)) (l P i) := by
          rw [← hij]
          exact dual_link_rev (hf i)
        exact (sheet_neighbor h hs hl (adjacent_swap ha) (f j)).unique
          hed (dual_link_rev (hf j))
      refine ⟨f 0, fun _ i j => ?_⟩
      rw [← translation_of_injective f inj i]
      exact ⟨fun edge => (nb i).unique edge (hf i), fun e => e.symm ▸ hf i⟩
    · exact ⟨0, fun bad => (ha bad).elim⟩
  choose v hv using one
  exact ⟨v, hv⟩

theorem voltage_symm (hv : Voltages R S l v) (ha : Adjacent S P Q) :
    v P Q = v Q P := by
  have edge := (hv P Q ha 0 (v P Q)).mpr (zero_add _).symm
  have back := (hv Q P (adjacent_swap ha) (v P Q) 0).mp (dual_link_rev edge)
  have aux : ∀ a b : Sheet, 0 = a + b → a = b := by decide
  exact aux _ _ back

/-- Every oriented lifted base edge gives exactly one incidence point. -/
theorem lifted_point (h : ValidInc 35 R) (hv : Voltages R S l v)
    (ha : Adjacent S P Q) (i : Sheet) :
    ∃! x, R x (l P i) = true ∧ R x (l Q (i + v P Q)) = true := by
  obtain ⟨hne, x, hx, hx'⟩ := (hv P Q ha i (i + v P Q)).mpr rfl
  refine ⟨x, ⟨hx, hx'⟩, ?_⟩
  intro y hy
  by_contra hyx
  exact hne (h.pair y x _ _ hyx hy.1 hx hy.2 hx')

end Cage70.Petersen

#print axioms Cage70.Petersen.choose_sections
#print axioms Cage70.Petersen.sheet_neighbor
#print axioms Cage70.Petersen.choose_voltages
#print axioms Cage70.Petersen.voltage_symm
#print axioms Cage70.Petersen.lifted_point
