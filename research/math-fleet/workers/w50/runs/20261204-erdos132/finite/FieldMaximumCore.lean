import FieldCoreContext

namespace Erdos132.FieldTables
open Finset
open Erdos132.PlanarGram (Plane)

def MaximumAvoiding (A B : Finset Plane) (D : ℝ) : Prop :=
  B⊆A ∧ avoids B D ∧ ∀ C⊆A, avoids C D → C.card≤B.card

theorem maximum_avoiding (A seed : Finset Plane) (D : ℝ) (sub : seed⊆A)
    (safe : avoids seed D) : ∃ B, MaximumAvoiding A B D ∧ seed.card≤B.card := by
  classical
  let candidates := A.powerset.filter (fun C => avoids C D)
  have mem (C : Finset Plane) : C∈candidates ↔ C⊆A ∧ avoids C D := by
    simp [candidates]
  obtain ⟨B,chosen,largest⟩ := candidates.exists_max_image Finset.card ⟨seed,(mem seed).mpr ⟨sub,safe⟩⟩
  have bound (C : Finset Plane) (inA : C⊆A) (ok : avoids C D) : C.card≤B.card :=
    largest C ((mem C).mpr ⟨inA,ok⟩)
  exact ⟨B,⟨((mem B).mp chosen).1,((mem B).mp chosen).2,bound⟩,bound seed sub safe⟩

theorem MaximumAvoiding.maximal {A B : Finset Plane} {D : ℝ}
    (h : MaximumAvoiding A B D) : MaximalAvoiding A B D := by
  refine ⟨h.2.1,?_⟩
  intro C includes sub safe
  exact (Finset.eq_of_subset_of_card_le includes (h.2.2 C sub safe)).symm

theorem MaximumAvoiding.replacement {A B C : Finset Plane} {D : ℝ}
    (h : MaximumAvoiding A B D) (sub : C⊆A) (safe : avoids C D) (same : C.card=B.card) :
    MaximumAvoiding A C D := by
  refine ⟨sub,safe,?_⟩
  intro E mem avoidsD
  rw [same]
  exact h.2.2 E mem avoidsD

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.maximum_avoiding
#print axioms Erdos132.FieldTables.MaximumAvoiding.maximal
#print axioms Erdos132.FieldTables.MaximumAvoiding.replacement
