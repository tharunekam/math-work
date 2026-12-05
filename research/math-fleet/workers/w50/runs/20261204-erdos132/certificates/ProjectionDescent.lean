module
public import ProjectionFinish
public import ProfileReindex
public section

namespace Erdos132.Coverage.ProjectionDescent

open Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded

/-- A complete nine-site graph can be rooted on a smaller catalogue index. -/
@[expose] def Lower (i : Id) (G : Graph 9) : Prop :=
  ∃ j : Id, j.val < i.val ∧ sites j = 6 ∧ excluded j = false ∧
    ∃ t : Triple, Embeds (ambient (codes j) t) G

theorem classified_of_embedding {G H : Graph 9} (e : Embeds G H) :
    Classified G → Classified H := by
  rintro ⟨j, status, sub⟩
  exact ⟨j, status, compose sub e⟩

/-- Every nine-site extension is classified once a step either classifies it directly
or exhibits an extension of a strictly smaller admissible root inside it. -/
theorem universal (step : ∀ i : Id, sites i = 6 → excluded i = false → ∀ t : Triple,
      Classified (ambient (codes i) t) ∨ Lower i (ambient (codes i) t)) :
    ∀ i : Id, sites i = 6 → excluded i = false → ∀ t : Triple,
      Classified (ambient (codes i) t) := by
  have byIndex (n : Nat) : ∀ i : Id, i.val = n → sites i = 6 → excluded i = false → ∀ t : Triple,
      Classified (ambient (codes i) t) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i eq six ok t
      rcases step i six ok t with done | ⟨j, smaller, jsix, jok, t', embedded⟩
      · exact done
      · exact classified_of_embedding embedded (ih j.val (eq ▸ smaller) j rfl jsix jok t')
  intro i
  exact byIndex i.val i rfl

/-- Extend a checked relabelling of six old sites to a nine-site rooted profile word.
The three remaining profiles and their mutual colours are reconstructed from the ambient graph. -/
theorem embedded_reroot (G : Graph 9) (symm : ∀ a b, G a b = G b a) (parent : Nat)
    (v : Fin 9 → Fin 9) (injectV : ∀ a b, v a = v b → a = b)
    (palette inverse : Fin 4 → Fin 4) (injectC : ∀ a b, palette a = palette b → a = b)
    (forward : ∀ c, palette (inverse c) = c) (backward : ∀ c, inverse (palette c) = c)
    (fixed : ∀ a b : Fin 6, a < b →
      G (v (ProfileReindex.old a)) (v (ProfileReindex.old b)) = palette (packed 6 parent a b)) :
    ∃ t : Triple, Embeds (ambient parent t) G := by
  let g : Graph 9 := fun a b => inverse (G (v a) (v b))
  have base (a b : Fin 6) (lt : a < b) :
      g (ProfileReindex.old a) (ProfileReindex.old b) = packed 6 parent a b :=
    (congrArg inverse (fixed a b lt)).trans (backward _)
  have gs (a b : Fin 9) : g a b = g b a := congrArg inverse (symm _ _)
  refine ⟨ProfileReindex.triple g, v, palette, injectV, injectC, ?_⟩
  intro a b ne
  have eq : ambient parent (ProfileReindex.triple g) a b = g a b := by
    change ProfileReindex.full parent (ProfileReindex.triple g) a b = g a b
    rcases (show a < b ∨ b < a by omega) with lt | gt
    · exact ProfileReindex.upper parent g base a b lt
    · exact (ProfileReindex.symmetric parent _ a b).trans
        ((ProfileReindex.upper parent g base b a gt).trans (gs b a))
  exact (forward _).symm.trans (congrArg palette eq.symm)

end Erdos132.Coverage.ProjectionDescent

#print axioms Erdos132.Coverage.ProjectionDescent.universal
#print axioms Erdos132.Coverage.ProjectionDescent.embedded_reroot
