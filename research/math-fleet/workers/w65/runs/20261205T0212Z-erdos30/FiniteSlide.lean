import FormalConjectures.ErdosProblems.«30»

/-! Integer Sidon certificates for a two-piece translation of a Bose ruler. -/

namespace W65.FiniteSlide

def sourceMarks : Finset ℕ := {0, 6, 8, 13, 25, 28, 29, 39}
def moving : Finset ℕ := {0, 6, 8, 13}
def translated : Finset ℕ := (sourceMarks \ moving) ∪ moving.image (· + 48)
def marks : Finset ℕ := {1, 4, 5, 15, 24, 30, 32, 37}

theorem slide_placement : translated.image (fun a => a - 24) = marks := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem slide_sidon : IsSidon (marks : Set ℕ) := by
  change ∀ a ∈ marks, ∀ b ∈ marks, ∀ c ∈ marks, ∀ d ∈ marks,
    a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b)
  decide

theorem slide_lower : 8 ≤ Erdos30.h 37 := by
  have inside : marks ⊆ Finset.Icc 1 37 := by decide
  have hc : marks.card = 8 := by decide
  rw [← hc]
  unfold Erdos30.h Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inside, slide_sidon⟩)

#print axioms slide_placement
#print axioms slide_sidon
#print axioms slide_lower

end W65.FiniteSlide
