import FourPointScaleGap
import TerminalDyadicChains

namespace Erdos132.FourPointChains
open Finset Erdos132.FourPointSeparated Erdos132.TerminalDyadicChains
open Erdos132.PlanarGram (Plane)
open scoped Classical

/-- Every four-site subset uses at least two dyadic classes, even relative
to an ambient terminal or positive scale outside the subset. -/
theorem no_common_chain (A : Finset Plane) (size : 3<A.card) (t : ℝ) :
    ¬ ∀ d ∈ lengths A, Reaches d t := by
  intro same
  obtain ⟨u,hu,v,hv,less,near⟩ := FourPointScaleGap.close_lengths A size
  obtain ⟨⟨x,y⟩,edge,eq⟩ := mem_image.mp hu
  have pos : 0<u := eq ▸ dist_pos.mpr (mem_offDiag.mp edge).2.2
  exact (not_lt_of_ge (separated pos less (same u hu) (same v hv))) near

/-- At least one chord of any three distinct neighbors on a positive
circle about an original site lies outside the central radius's chain. -/
theorem other_chord {o a b c : Plane} {d t : ℝ} (positive : 0<d) (chain : Reaches d t)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (oa : dist o a=d) (ob : dist o b=d) (oc : dist o c=d) :
    ¬Reaches (dist a b) t ∨ ¬Reaches (dist a c) t ∨ ¬Reaches (dist b c) t := by
  classical
  by_cases first : Reaches (dist a b) t
  · by_cases second : Reaches (dist a c) t
    · refine Or.inr (Or.inr ?_)
      intro third
      have na : o≠a := dist_pos.mp (oa.symm ▸ positive)
      have nb : o≠b := dist_pos.mp (ob.symm ▸ positive)
      have nc : o≠c := dist_pos.mp (oc.symm ▸ positive)
      let A : Finset Plane := {o,a,b,c}
      have four : 3<A.card := by simp [A,na,nb,nc,ab,ac,bc]
      have armA : Reaches (dist o a) t := oa.symm ▸ chain
      have armB : Reaches (dist o b) t := ob.symm ▸ chain
      have armC : Reaches (dist o c) t := oc.symm ▸ chain
      apply no_common_chain A four t
      intro z hz
      obtain ⟨⟨x,y⟩,edge,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy,different⟩ := mem_offDiag.mp edge
      simp only [A,mem_insert,mem_singleton] at hx hy
      have reverse {p q : Plane} (h : Reaches (dist p q) t) : Reaches (dist q p) t := by
        simpa only [dist_comm q p] using h
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first | exact False.elim (different rfl) | assumption | apply reverse; assumption
    · exact Or.inr (Or.inl second)
  · exact Or.inl first

end Erdos132.FourPointChains

#print axioms Erdos132.FourPointChains.no_common_chain
#print axioms Erdos132.FourPointChains.other_chord
