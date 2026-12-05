import ThirteenOrbitRepresentatives
import ReindexedPattern

namespace Erdos132.ThirteenWordOrbit

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ReindexedPattern (edge Matches)
open Erdos132.ExtensionCensus (Plane)

def site {w r : ℕ} {c : Certificate} (h : Checked w r c) (i : Vertex) : Vertex :=
  ⟨vertex c i.val, (site_law h i.isLt).1⟩

private theorem site_injective {w r : ℕ} {c : Certificate} (h : Checked w r c) :
    Function.Injective (site h) := by
  intro i j eq
  apply Fin.ext
  calc
    i.val = backVertex c (vertex c i.val) := (site_law h i.isLt).2.symm
    _ = backVertex c (vertex c j.val) := congrArg (backVertex c) (congrArg Fin.val eq)
    _ = j.val := (site_law h j.isLt).2

noncomputable def permutation {w r : ℕ} {c : Certificate} (h : Checked w r c) :
    Equiv.Perm Vertex :=
  Equiv.ofBijective (site h) ⟨site_injective h,Finite.injective_iff_surjective.mp (site_injective h)⟩

private theorem ordered (w : ℕ) (e : Edge) :
    colour w e.val.1.val e.val.2.val = code w e := by
  have lt : e.val.1.val < e.val.2.val := e.property
  simp only [colour, min_eq_left lt.le, max_eq_right lt.le, code, Erdos132.ThirteenCuts.colour]

private theorem transported (w : ℕ) (σ : Equiv.Perm Vertex) (e : Edge) :
    code w (edge σ e) = colour w (σ e.val.1).val (σ e.val.2).val := by
  by_cases h : σ e.val.1 < σ e.val.2
  · have h' : (σ e.val.1).val ≤ (σ e.val.2).val := h.le
    simp only [edge, dif_pos h, code, colour, Erdos132.ThirteenCuts.colour,
      min_eq_left h', max_eq_right h']
  · have h' : (σ e.val.2).val ≤ (σ e.val.1).val := le_of_not_gt h
    simp only [edge, dif_neg h, code, colour, Erdos132.ThirteenCuts.colour,
      min_eq_right h', max_eq_left h']

theorem matches {w r : ℕ} {c : Certificate} (h : Checked w r c) :
    Matches r w (permutation h) := by
  have digit (e : Edge) : code w (edge (permutation h) e) = label c (code r e) := by
    rw [transported]
    exact (edge_law h e.val.1.isLt e.val.2.isLt e.property).trans (congrArg (label c) (ordered r e))
  intro e g
  rw [digit e,digit g]
  constructor
  · exact congrArg (label c)
  · intro same
    have bound (x : Edge) : code r x < 8 := Nat.mod_lt _ (by decide)
    exact (palette_law h (bound e)).symm.trans
      ((congrArg (backLabel c) same).trans (palette_law h (bound g)))

/-- The certified permutations transport the entire measured equality relation to a named representative. -/
theorem measured_representative {w : ℕ} (covered : Covered w) (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code w e = code w g ↔ radius f e = radius f g) :
    ∃ i : Fin 325, ∃ σ : Equiv.Perm Vertex, Matches (representative i) w σ ∧
      ∀ e g : Edge, code (representative i) e = code (representative i) g ↔
        radius (σ.toEmbedding.trans f) e = radius (σ.toEmbedding.trans f) g := by
  obtain ⟨i,c,h⟩ := covered
  exact ⟨i,permutation h,matches h,Erdos132.ReindexedPattern.reindexed _ (matches h) f physical⟩

end Erdos132.ThirteenWordOrbit
#print axioms Erdos132.ThirteenWordOrbit.matches
#print axioms Erdos132.ThirteenWordOrbit.measured_representative
