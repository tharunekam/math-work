import PaletteTransport

namespace EFL11.Cyclic

theorem rename_refl (E : Block) : rename (Equiv.refl _) E = E := by simp [rename]

theorem rename_trans (p q : Point ≃ Point) (E : Block) :
    rename (p.trans q) E = rename q (rename p E) := by
  ext v
  obtain ⟨u,rfl⟩ := (p.trans q).surjective v
  rw [mem_rename]
  change u ∈ E ↔ q (p u) ∈ rename q (rename p E)
  rw [mem_rename, mem_rename]

theorem relabel_trans (p q : Point ≃ Point) (P : Finset Block) :
    relabel (p.trans q) P = relabel q (relabel p P) := by
  classical
  simp only [relabel, Finset.image_image, Function.comp_def]
  exact congrArg (fun f : Block → Block => P.image f) (funext (rename_trans p q))

theorem relabel_insert (p : Point ≃ Point) (E : Block) (P : Finset Block) :
    relabel p (insert E P) = insert (rename p E) (relabel p P) := by
  classical
  simp [relabel]

theorem packing_mono {P Q : Finset Block} (sub : P ⊆ Q) (ok : packing Q) : packing P :=
  ⟨fun E hE => ok.1 E (sub hE),fun E hE F hF => ok.2 E (sub hE) F (sub hF)⟩

theorem packing_relabel (p : Point ≃ Point) {P : Finset Block} (h : packing P) :
    packing (relabel p P) := by
  constructor
  · intro E hE
    obtain ⟨E,hOldE,rfl⟩ := Finset.mem_image.mp hE
    simpa only [card_rename] using h.1 E hOldE
  · intro E hE F hF hEF
    obtain ⟨E,hOldE,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨F,hOldF,rfl⟩ := Finset.mem_image.mp hF
    have old := h.2 E hOldE F hOldF (fun eq => hEF (congrArg _ eq))
    have comm : rename p (E ∩ F) = rename p E ∩ rename p F := by
      ext v
      obtain ⟨u,rfl⟩ := p.surjective v
      simp only [mem_rename, Finset.mem_inter]
    simpa only [← comm, card_rename] using old

/-- The finite table has to cover only the possible additions to each listed
representative. A separate isomorphism maps each allowed addition to its listed
child. No assumption of uniqueness of representatives is required. -/
theorem orbit_cover (classes : Finset Block → Prop) (empty : classes ∅)
    (step : ∀ P, classes P → ∀ E, E ∉ P → packing (insert E P) →
      ∃ q : Point ≃ Point, classes (relabel q (insert E P))) :
    ∀ P, packing P → ∃ p : Point ≃ Point, classes (relabel p P) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨Equiv.refl _,by simpa [relabel] using empty⟩
  | @insert E P hEP ih =>
    intro ok
    obtain ⟨p,hP⟩ := ih (packing_mono (Finset.subset_insert E P) ok)
    have absent : rename p E ∉ relabel p P := by
      intro h
      obtain ⟨F,hF,eq⟩ := Finset.mem_image.mp h
      exact hEP ((rename_injective p eq) ▸ hF)
    have valid : packing (insert (rename p E) (relabel p P)) := by
      simpa only [relabel_insert] using packing_relabel p ok
    obtain ⟨q,hq⟩ := step _ hP _ absent valid
    exact ⟨p.trans q,by simpa only [relabel_trans,relabel_insert,rename_trans] using hq⟩

theorem all_packed_palettes (classes : Finset Block → Prop) (empty : classes ∅)
    (step : ∀ P, classes P → ∀ E, E ∉ P → packing (insert E P) →
      ∃ q : Point ≃ Point, classes (relabel q (insert E P)))
    (colored : ∀ P, classes P → hasPalette P) (P : Finset Block) (ok : packing P) :
    hasPalette P := by
  obtain ⟨p,hp⟩ := orbit_cover classes empty step P ok
  exact palette_pullback p P (colored _ hp)

#print axioms all_packed_palettes
end EFL11.Cyclic
