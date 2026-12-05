import Mathlib

open Finset

namespace W64.PairPalette

/-- Reserve one color before taking distinct representatives. Only subfamilies
whose union contains that color require one extra available color. -/
theorem reserve_color_representatives {E C : Type*} [DecidableEq E] [DecidableEq C]
    (S : Finset E) (L : E → Finset C) (k : C)
    (hall : ∀ T ⊆ S, T.card ≤ (T.biUnion L).card)
    (slack : ∀ T ⊆ S, k ∈ T.biUnion L → T.card < (T.biUnion L).card) :
    ∃ g : S → C, Function.Injective g ∧ ∀ e : S, g e ∈ L e.val ∧ g e ≠ k := by
  classical
  have existsReps := (all_card_le_biUnion_card_iff_exists_injective
    (fun e : S => (L e.val).erase k)).mp
  have h (T : Finset S) : T.card ≤ (T.biUnion (fun e : S => (L e.val).erase k)).card := by
    let R := T.image (fun e : S => e.val)
    have sub : R ⊆ S := by
      intro e he
      obtain ⟨f, _, rfl⟩ := mem_image.mp he
      exact f.property
    have size : R.card = T.card := card_image_of_injective T Subtype.val_injective
    have same : (R.biUnion L).erase k = T.biUnion (fun e : S => (L e.val).erase k) := by
      ext x
      constructor
      · intro hx
        obtain ⟨ne, allowed⟩ := mem_erase.mp hx
        obtain ⟨e, he, listed⟩ := mem_biUnion.mp allowed
        obtain ⟨f, hf, rfl⟩ := mem_image.mp he
        exact mem_biUnion.mpr ⟨f,hf,mem_erase.mpr ⟨ne,listed⟩⟩
      · intro hx
        obtain ⟨e, he, good⟩ := mem_biUnion.mp hx
        obtain ⟨ne,listed⟩ := mem_erase.mp good
        exact mem_erase.mpr ⟨ne,mem_biUnion.mpr ⟨e.val,mem_image.mpr ⟨e,he,rfl⟩,listed⟩⟩
    rw [← same, ← size]
    by_cases hit : k ∈ R.biUnion L
    · rw [card_erase_of_mem hit]
      have count := slack R sub hit
      omega
    · rw [erase_eq_of_notMem hit]
      exact hall R sub
  obtain ⟨g, inj, inside⟩ := existsReps h
  exact ⟨g,inj,fun e => ⟨(mem_erase.mp (inside e)).2,(mem_erase.mp (inside e)).1⟩⟩

/-- Two disjoint edges may use the reserved color. All other edges get
distinct representatives, so every pair of intersecting edges is separated. -/
theorem repeat_on_disjoint_pair {V C : Type*} [DecidableEq V] [DecidableEq C]
    (P : Finset (Finset V)) (L : Finset V → Finset C) (k : C)
    {a b : Finset V} (apart : Disjoint a b) (ka : k ∈ L a) (kb : k ∈ L b)
    (hall : ∀ T ⊆ (P.erase a).erase b, T.card ≤ (T.biUnion L).card)
    (slack : ∀ T ⊆ (P.erase a).erase b, k ∈ T.biUnion L → T.card < (T.biUnion L).card) :
    ∃ g : Finset V → C, (∀ e ∈ P, g e ∈ L e) ∧
      ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).Nonempty → g e ≠ g f := by
  classical
  let S := (P.erase a).erase b
  obtain ⟨g,inj,listed⟩ := reserve_color_representatives S L k hall slack
  let color (e : Finset V) := if he : e ∈ S then g ⟨e,he⟩ else k
  have removed (e : Finset V) (he : e ∈ P) (missing : e ∉ S) : e = a ∨ e = b := by
    by_contra! diff
    exact missing (mem_erase.mpr ⟨diff.2,mem_erase.mpr ⟨diff.1,he⟩⟩)
  refine ⟨color, ?_, ?_⟩
  · intro e he
    by_cases live : e ∈ S
    · rw [show color e = g ⟨e,live⟩ from dif_pos live]
      exact (listed ⟨e,live⟩).1
    · rw [show color e = k from dif_neg live]
      rcases removed e he live with h | h
      · exact h ▸ ka
      · exact h ▸ kb
  · intro e he f hf ne meet eqn
    by_cases es : e ∈ S
    · by_cases fs : f ∈ S
      · have same : g ⟨e,es⟩ = g ⟨f,fs⟩ := by simpa only [color,dif_pos es,dif_pos fs] using eqn
        exact ne (congrArg Subtype.val (inj same))
      · exact (listed ⟨e,es⟩).2 (by simpa only [color,dif_pos es,dif_neg fs] using eqn)
    · by_cases fs : f ∈ S
      · exact (listed ⟨f,fs⟩).2 (by simpa only [color,dif_pos fs,dif_neg es] using eqn.symm)
      · rcases removed e he es with rfl | rfl <;> rcases removed f hf fs with rfl | rfl
        · exact ne rfl
        · exact not_disjoint_iff_nonempty_inter.mpr meet apart
        · exact not_disjoint_iff_nonempty_inter.mpr meet apart.symm
        · exact ne rfl

end W64.PairPalette
