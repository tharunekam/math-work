import DisjointBlockers
import MobilePairs
import PairClasses
import PaletteInsertion

open Finset

namespace Erdos19Packing

/-- A deletion coloring whose classes all have at least two members extends
in the uniform cardinality range. The distinguished line may change during
the insertion, but the palette remains Fin n. -/
theorem extend_nonsingle_deletion_coloring {n r : ℕ}
    (K : Finset (Finset (Fin n))) (x : Finset (Fin n)) (c : Finset (Fin n) → Fin n)
    (hr : 3 ≤ r) (high : 2 * r * r - r ≤ n)
    (uniform : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hx : x ∈ K)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (hmin : ∀ i : Fin n, 2 ≤ ((K.erase x).filter (fun A => c A = i)).card)
    (cutoff : K.card + (2 * ((n - 1) / (r - 1) + (r - 1) * (r - 1)) + r * r) ≤ 3 * n) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  by_cases hit : ∀ i : Fin n, ∃ A ∈ K.erase x, (x ∩ A).Nonempty ∧ c A = i
  · obtain ⟨y, hy, z, hz, hxy, hxz, dyz, _, uy, uz⟩ :=
      disjoint_unique_blockers K hx hr high le_rfl uniform linear c hit
    obtain ⟨many, _, covered, pairs, apart⟩ := deleted_pair_classes K x c hx hmin cutoff
    have cy := mem_erase.mp hy
    have cz := mem_erase.mp hz
    obtain ⟨g, hg, free⟩ := three_hole_absorption K (deletedPairClasses K x c) x y z
      (by omega) uniform linear hx cy.2 cz.2 cy.1.symm cz.1.symm hxy hxz dyz
      (fun g hg A hA => mem_of_mem_erase (covered g hg hA)) (fun g hg => (pairs g hg).le)
      apart many
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    have berth (a : Finset (Fin n)) (h : ∀ A ∈ deletedFiber K x c i, Disjoint a A) :
        ∀ A ∈ K, A ≠ x → c A = i → Disjoint a A := by
      intro A hA ax ai
      exact h A (mem_filter.mpr ⟨mem_erase.mpr ⟨ax,hA⟩, ai⟩)
    rcases free with fx | fy | fz
    · exact fill_free_deletion_color K x c old i (berth x fx)
    · exact fill_mobile_deletion_color K x y c hx cy.2 cy.1.symm
        (card_pos.mp (by rw [uniform y cy.2]; omega)) old
        (fun A hA ax => uy A (mem_erase.mpr ⟨ax,hA⟩)) i (berth y fy)
    · exact fill_mobile_deletion_color K x z c hx cz.2 cz.1.symm
        (card_pos.mp (by rw [uniform z cz.2]; omega)) old
        (fun A hA ax => uz A (mem_erase.mpr ⟨ax,hA⟩)) i (berth z fz)
  · push Not at hit
    obtain ⟨i, none⟩ := hit
    apply fill_free_deletion_color K x c old i
    intro A hA ax ai
    by_contra blocked
    exact none A (mem_erase.mpr ⟨ax,hA⟩) (not_disjoint_iff_nonempty_inter.mp blocked) ai

end Erdos19Packing
