import TableCompletion
import IntersectData

namespace EFL11.Intersecting
open E19Enum EFL11.Cyclic EFL11.CodeBridge EFL11.PaletteCheck EFL11.IntersectData

/-- Every two different triple blocks have a common point. -/
def meeting (P : Finset Block) : Prop :=
  ∀ E ∈ P, ∀ B ∈ P, E ≠ B → (E ∩ B).Nonempty

theorem meeting_subset {P Q : Finset Block} (sub : P ⊆ Q) (good : meeting Q) : meeting P :=
  fun E e B b different => good E (sub e) B (sub b) different

theorem meeting_relabel (p : Point ≃ Point) {P : Finset Block} (good : meeting P) :
    meeting (relabel p P) := by
  intro A hA B hB different
  obtain ⟨A0,hOldA,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B0,hOldB,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨v,hv⟩ := good A0 hOldA B0 hOldB (fun eq => different (congrArg _ eq))
  exact ⟨p v,Finset.mem_inter.mpr
    ⟨(mem_rename p A0 v).2 (Finset.mem_inter.mp hv).1,
     (mem_rename p B0 v).2 (Finset.mem_inter.mp hv).2⟩⟩

private theorem relabel_identity (P : Finset Block) : relabel (Equiv.refl _) P = P := by
  ext B
  constructor
  · intro h
    obtain ⟨C, hC, eqn⟩ := Finset.mem_image.mp h
    rw [rename_refl] at eqn
    exact eqn ▸ hC
  · intro h
    exact Finset.mem_image.mpr ⟨B, h, rename_refl B⟩

/-- Enlarging the listed class by all objects outside a hereditary invariant
allows ordinary one-block orbit induction to require only internal extensions.
The invariant is needed again when extracting a genuine listed row. -/
theorem hereditary_cover (keep : Finset Block → Prop)
    (down : ∀ {P Q}, P ⊆ Q → keep Q → keep P)
    (invariant : ∀ (p : Point ≃ Point) (P), keep P → keep (relabel p P))
    (classes : Finset Block → Prop) (empty : classes ∅)
    (step : ∀ P, classes P → ∀ E, E ∉ P → packing (insert E P) → keep (insert E P) →
      ∃ q : Point ≃ Point, classes (relabel q (insert E P)))
    (P : Finset Block) (packed : packing P) (good : keep P) :
    ∃ p : Point ≃ Point, classes (relabel p P) := by
  classical
  let enlarged := fun S : Finset Block => ¬keep S ∨ classes S
  have e0 : enlarged ∅ := Or.inr empty
  have extend : ∀ S, enlarged S → ∀ E, E ∉ S → packing (insert E S) →
      ∃ q : Point ≃ Point, enlarged (relabel q (insert E S)) := by
    intro S hs E absent valid
    by_cases keepChild : keep (insert E S)
    · have keepParent := down (Finset.subset_insert E S) keepChild
      have listedS : classes S := hs.resolve_left (fun h => h keepParent)
      obtain ⟨q,hq⟩ := step S listedS E absent valid keepChild
      exact ⟨q,Or.inr hq⟩
    · refine ⟨Equiv.refl _,Or.inl ?_⟩
      simpa only [relabel_identity] using keepChild
  obtain ⟨p,hp⟩ := orbit_cover enlarged e0 extend P packed
  exact ⟨p,hp.resolve_left (fun h => h (invariant p P good))⟩

def inTable (P : Finset Block) : Prop := ∃ j : Nat, j < 12 ∧ decodeState (state j) = P

theorem add_to_table (Q : Finset Block) (listedQ : inTable Q) (E : Block) (absent : E ∉ Q)
    (good : packing (insert E Q)) (inter : meeting (insert E Q)) :
    ∃ e : Point ≃ Point, inTable (relabel e (insert E Q)) := by
  classical
  obtain ⟨j,hj,rfl⟩ := listedQ
  obtain ⟨i,hi,decode⟩ := encode_block (good.1 E (by simp))
  have compatible : ∀ F ∈ decodeState (state j), (F ∩ decodeBlock i).card ≤ 1 := by
    intro F hF
    rw [decode]
    exact good.2 F (Finset.mem_insert_of_mem hF) E (Finset.mem_insert_self E _)
      (fun eq => absent (eq ▸ hF))
  have ok := allowed_from_disjoint hi (state_bounds j hj) compatible
  have touch : ∀ b ∈ state j, (decodeBlock i ∩ decodeBlock b).Nonempty := by
    intro b hb
    have hm : decodeBlock b ∈ decodeState (state j) :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)
    rw [decode]
    apply inter E (Finset.mem_insert_self E _) (decodeBlock b) (Finset.mem_insert_of_mem hm)
    intro eq
    apply absent
    simpa only [eq] using hm
  obtain ⟨p,k,hk,per,hnext⟩ := next_state j hj i hi ok touch
  obtain ⟨e,he⟩ := permutation_exists p per
  have extended : ∀ l ∈ i :: state j, l < 165 := by
    intro l hl
    rcases List.mem_cons.mp hl with eq | h
    · simpa only [eq] using hi
    · exact state_bounds j hj l h
  obtain ⟨_,mapped⟩ := decode_list_image p e he (i::state j) extended
  refine ⟨e,k,hk,?_⟩
  rw [hnext]
  simpa only [decode_cons,decode] using mapped

theorem every_intersecting_packing_hasPalette (P : Finset Block) (packed : packing P)
    (good : meeting P) : hasPalette P := by
  have empty : inTable ∅ := ⟨0,by decide,by rw [state_empty]; rfl⟩
  obtain ⟨p,j,hj,eq⟩ := hereditary_cover meeting (fun h h' => meeting_subset h h')
    (fun p _ h => meeting_relabel p h) inTable empty add_to_table P packed good
  apply palette_pullback p P
  rw [← eq]
  exact state_palette j hj

#print axioms every_intersecting_packing_hasPalette

end EFL11.Intersecting
