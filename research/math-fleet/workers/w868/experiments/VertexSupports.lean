import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option warningAsError true

namespace W868.VertexSupports

variable {I V : Type*}

theorem countable_exhaustion {s : Set I} (hc : s.Countable) :
    ∃ F : ℕ → Finset I, Monotone F ∧
      ∀ i : I, i ∈ s ↔ ∃ n, i ∈ F n := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨f, hf⟩ := hc.exists_eq_range hs
    refine ⟨fun n => (Finset.range n).image f, ?_, ?_⟩
    · exact (Finset.image_mono f).comp Finset.range_mono
    · intro i
      rw [hf]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + 1, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩⟩
      · rintro ⟨n, hn⟩
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
        exact ⟨k, rfl⟩
  · refine ⟨fun _ => ∅, monotone_const, ?_⟩
    intro i
    constructor
    · intro hi
      exact (hs ⟨i, hi⟩).elim
    · rintro ⟨n, hn⟩
      simp at hn

theorem vertex_support_exhaustions (S : V → Set I) (hc : ∀ v, (S v).Countable) :
    ∃ F : V → ℕ → Finset I, (∀ v, Monotone (F v)) ∧
      (∀ v i, i ∈ S v ↔ ∃ n, i ∈ F v n) ∧
      ∀ u v (K : Finset I), (↑K : Set I) ⊆ S u ∪ S v →
        ∃ n, (↑K : Set I) ⊆ (↑(F u n) : Set I) ∪ (↑(F v n) : Set I) := by
  classical
  choose F monoF covers using fun v => countable_exhaustion (hc v)
  refine ⟨F, monoF, covers, ?_⟩
  intro u v K hK
  have point (i : K) : ∃ n, i.val ∈ F u n ∨ i.val ∈ F v n := by
    rcases hK i.property with hu | hv
    · obtain ⟨n, hn⟩ := (covers u i.val).mp hu
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := (covers v i.val).mp hv
      exact ⟨n, Or.inr hn⟩
  choose stage hstage using point
  refine ⟨K.attach.sup stage, ?_⟩
  intro i hi
  let q : K := ⟨i, hi⟩
  have bound : stage q ≤ K.attach.sup stage :=
    Finset.le_sup (f := stage) (Finset.mem_attach K q)
  exact (hstage q).elim (fun h => Or.inl (monoF u bound h)) (fun h => Or.inr (monoF v bound h))

end W868.VertexSupports

#print axioms W868.VertexSupports.countable_exhaustion
#print axioms W868.VertexSupports.vertex_support_exhaustions
