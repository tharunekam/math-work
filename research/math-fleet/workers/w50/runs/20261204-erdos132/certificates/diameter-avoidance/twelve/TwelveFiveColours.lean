import TwelvePhysicalInputs
import TwelveRechart
import TwelveAllModels
import AmalgamationLevel9

namespace Erdos132.TwelvePhysical
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables.CatalogueWord (word)
open Erdos132.PatternRestriction (Colouring Realizable)
open Erdos132.NineTenReduction (spectrum)
open OMA.S_erdos_132 (rareDistances)

/-- For twelve arbitrary planar sites with at most five distinct positive distances,
at least two are realized by at most twelve unordered pairs. -/
theorem five_colours (A : Finset Plane) (size : A.card=12) (limit : (spectrum A).card≤5) :
    2≤(rareDistances A).card := by
  classical
  by_contra! small
  obtain ⟨n,x,R,sizes,context,largest,short⟩ := inputs A size (by omega) limit
  let d : Colouring n 4 := fun i j => if h : i<j then Classical.choose (short i j h) else 0
  have measured (i j : Fin n) (lt : i<j) : dist (x i.val) (x j.val)=R (d i j).val := by
    simpa only [d,dif_pos lt] using Classical.choose_spec (short i j lt)
  have real : Realizable d := by
    refine ⟨fun i => x i.val,fun k => (R k.val)^2,?_,context.square_injective,?_⟩
    · intro i j eq
      apply Fin.ext
      by_contra ne
      exact context.distinct i.val i.isLt j.val j.isLt ne eq
    · intro i j lt
      exact congrArg (fun a : ℝ => a^2) (measured i j lt)
  rcases sizes with rfl | rfl
  · obtain ⟨j,lo,hi,⟨e⟩⟩ := Erdos132.Amalgamation.eight_models d real
    exact eliminate_embedding context largest d measured (Or.inr (Or.inr (Or.inl ⟨rfl,lo,hi⟩)))
      e (all_eight j lo hi)
  · obtain ⟨j,lo,hi,⟨e⟩⟩ := Erdos132.Amalgamation.nine_models d real
    exact eliminate_embedding context largest d measured (Or.inr (Or.inr (Or.inr ⟨rfl,lo,hi⟩)))
      e (all_nine j lo hi)

end Erdos132.TwelvePhysical
#print axioms Erdos132.TwelvePhysical.five_colours
