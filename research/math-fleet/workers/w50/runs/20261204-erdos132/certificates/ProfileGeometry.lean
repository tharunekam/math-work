import CoverageInduction
import ProfileReindex
import ProfileOrbit

namespace Erdos132.Coverage.ProfileGeometry

open Erdos132.PatternRestriction
open Erdos132.Coverage.Catalogue
open Erdos132.Coverage.ProfileReindex

def firstSix (d : Colouring 9 4) : Colouring 6 4 := fun i j => d (old i) (old j)

theorem first_label (d : Colouring 9 4) (a b : Fin 6) :
    label (firstSix d) a b = label d (old a) (old b) := by
  by_cases h : a ≤ b
  · have h' : old a ≤ old b := h
    simp only [label, firstSix, min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h']
  · have rev : b ≤ a := (lt_of_not_ge h).le
    have rev' : old b ≤ old a := rev
    simp only [label, firstSix, min_eq_right rev, max_eq_left rev, min_eq_right rev', max_eq_left rev']

def takeSix (d : Colouring 9 4) : Embedding (firstSix d) d where
  site := ⟨old, fun _ _ h => Fin.ext (congrArg (fun z : Fin 9 => z.val) h)⟩
  colour := Function.Embedding.refl _
  edges i j _ := (first_label d i j).symm

private noncomputable def permutation {n : Nat} (f : Fin n ↪ Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)

abbrev RootCoverage :=
  ∀ d : Colouring 6 4, Realizable d →
    ∃ i : Id, sites i = 6 ∧ ReducedExcluded.excluded i = false ∧
      Nonempty (Embedding (packed 6 (codes i)) d)

abbrev JoinCoverage :=
  ∀ i : Id, sites i = 6 → ReducedExcluded.excluded i = false →
    ∀ t : TriangleJoin.Triple, ∃ j : Id,
      (ReducedExcluded.excluded j = true ∨ kept j = true ∧ sites j = 9) ∧
        ProfileOrbit.Embeds (ProfileOrbit.model (sites j) (codes j)) (full (codes i) t)

abbrev RealizedJoinCoverage :=
  ∀ i : Id, sites i = 6 → ReducedExcluded.excluded i = false → Realizable (packed 6 (codes i)) →
    ∀ t : TriangleJoin.Triple, ∃ j : Id,
      (ReducedExcluded.excluded j = true ∨ kept j = true ∧ sites j = 9) ∧
        ProfileOrbit.Embeds (ProfileOrbit.model (sites j) (codes j)) (full (codes i) t)

/-- Every realizable nine-site colouring restricts to one of the admissible
six-site roots. Relabel that root, fix the three remaining sites, and use
the profile join to transport a nine-site model back to the original sites. -/
theorem nine_of_realized_roots (roots : RootCoverage) (join : RealizedJoinCoverage)
    (exclude : ∀ i : Id, ReducedExcluded.excluded i = true → ¬Realizable (packed (sites i) (codes i)))
    (d : Colouring 9 4) (realized : Realizable d) :
    ∃ j : Id, kept j = true ∧ sites j = 9 ∧ Nonempty (Embedding (packed 9 (codes j)) d) := by
  obtain ⟨i, six, allowed, ⟨e⟩⟩ := roots (firstSix d) (restrict_realization (takeSix d) realized)
  let v := permutation e.site
  let u := permutation e.colour
  let w := extendPerm (extendPerm (extendPerm v))
  let g : Colouring 9 4 := fun a b => u.symm (label d (w a) (w b))
  have old_site (a : Fin 6) : w (old a) = old (v a) := by
    simp only [w, old, extend_old]
  have base (a b : Fin 6) (h : a < b) : g (old a) (old b) = packed 6 (codes i) a b := by
    have edge := e.edges a b h.ne
    change label (firstSix d) (v a) (v b) = u (label (packed 6 (codes i)) a b) at edge
    rw [first_label] at edge
    change u.symm (label d (w (old a)) (w (old b))) = _
    rw [old_site a, old_site b, edge, u.symm_apply_apply]
    exact congrArg₂ (packed 6 (codes i)) (min_eq_left h.le) (max_eq_right h.le)
  have symm_g (a b : Fin 9) : g a b = g b a := by
    apply congrArg u.symm
    unfold label
    rw [min_comm (w a) (w b), max_comm (w a) (w b)]
  have back (a b : Fin 9) (ne : a ≠ b) :
      u (full (codes i) (triple g) a b) = label d (w a) (w b) := by
    have equality : full (codes i) (triple g) a b = g a b := by
      rcases lt_or_gt_of_ne ne with h | h
      · exact ProfileReindex.upper (codes i) g base a b h
      · rw [symmetric (codes i) (triple g) a b, ProfileReindex.upper (codes i) g base b a h, symm_g b a]
    rw [equality]
    exact u.apply_symm_apply _
  have actual_root := restrict_realization e (restrict_realization (takeSix d) realized)
  obtain ⟨j, status, f, p, fi, pi, edge⟩ := join i six allowed actual_root (triple g)
  have f_inj : Function.Injective f := fun _ _ h => fi _ _ h
  have p_inj : Function.Injective p := fun _ _ h => pi _ _ h
  let result : Embedding (packed (sites j) (codes j)) d := {
    site := ⟨w ∘ f, w.injective.comp f_inj⟩
    colour := ⟨u ∘ p, u.injective.comp p_inj⟩
    edges := by
      intro a b ne
      change label d (w (f a)) (w (f b)) = u (p (label (packed (sites j) (codes j)) a b))
      exact (back (f a) (f b) (f_inj.ne ne)).symm.trans (congrArg u (by
        simpa only [ProfileOrbit.model, label, lower, upper, min_def, max_def] using edge a b ne))
  }
  rcases status with bad | ⟨kept', size⟩
  · exact (exclude j bad (restrict_realization result realized)).elim
  · refine ⟨j, kept', size, ?_⟩
    exact reindex_site_count size result

/-- The unrestricted certificate also supplies a certificate for every realized root. -/
theorem nine (roots : RootCoverage) (join : JoinCoverage)
    (exclude : ∀ i : Id, ReducedExcluded.excluded i = true → ¬Realizable (packed (sites i) (codes i)))
    (d : Colouring 9 4) (realized : Realizable d) :
    ∃ j : Id, kept j = true ∧ sites j = 9 ∧ Nonempty (Embedding (packed 9 (codes j)) d) :=
  nine_of_realized_roots roots (fun i hi allowed _ t => join i hi allowed t) exclude d realized

end Erdos132.Coverage.ProfileGeometry

#print axioms Erdos132.Coverage.ProfileGeometry.takeSix
#print axioms Erdos132.Coverage.ProfileGeometry.nine

#print axioms Erdos132.Coverage.ProfileGeometry.nine_of_realized_roots
