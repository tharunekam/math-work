import Mathlib

/-! Representative extension completeness for hereditary defect screens.
The orbit roster, projective action and feasibility checks remain premises. -/
namespace FleetHelpers.FiveCoverPGOrbitExtension

/-- It suffices to extend one representative of each allowed predecessor
orbit. The permitted equivalences can be restricted to projective maps. -/
theorem representative_extension {α : Type*} [DecidableEq α]
    (good : (α ≃ α) → Prop) (allowed : Finset α → Prop)
    (reps : Finset (Finset α)) (D : Finset α) (n : ℕ)
    (hc : D.card = n + 1)
    (hher : ∀ x ∈ D, allowed (D.erase x))
    (hrep : ∀ S : Finset α, S.card = n → allowed S →
      ∃ e : α ≃ α, good e ∧ S.image e ∈ reps) :
    ∃ e : α ≃ α, good e ∧
      ∃ R ∈ reps, ∃ x ∉ R, D.image e = insert x R := by
  have hpos : 0 < D.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hcard : (D.erase x).card = n := by
    have h := Finset.card_erase_of_mem hx
    omega
  obtain ⟨e, he, hR⟩ := hrep (D.erase x) hcard (hher x hx)
  have hnot : e x ∉ (D.erase x).image e := by
    intro h
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hy).1 (e.injective heq)
  refine ⟨e, he, (D.erase x).image e, hR, e x, hnot, ?_⟩
  rw [← Finset.image_insert, Finset.insert_erase hx]

/-- A sound hereditary filter and sound exclusions for every representative
extension rule out the full next size, provided feasibility is invariant
under the permitted relabelings. -/
theorem exclude_by_extensions {α : Type*} [DecidableEq α]
    (good : (α ≃ α) → Prop) (allowed feasible : Finset α → Prop)
    (reps : Finset (Finset α)) (D : Finset α) (n : ℕ)
    (hc : D.card = n + 1)
    (hher : feasible D → ∀ x ∈ D, allowed (D.erase x))
    (hrep : ∀ S : Finset α, S.card = n → allowed S →
      ∃ e : α ≃ α, good e ∧ S.image e ∈ reps)
    (hinv : ∀ e : α ≃ α, good e → feasible D → feasible (D.image e))
    (hbad : ∀ R ∈ reps, ∀ x ∉ R, ¬ feasible (insert x R)) :
    ¬ feasible D := by
  intro h
  obtain ⟨e, he, R, hR, x, hx, hEq⟩ :=
    representative_extension good allowed reps D n hc (hher h) hrep
  have hf := hinv e he h
  rw [hEq] at hf
  exact hbad R hR x hx hf

end FleetHelpers.FiveCoverPGOrbitExtension
