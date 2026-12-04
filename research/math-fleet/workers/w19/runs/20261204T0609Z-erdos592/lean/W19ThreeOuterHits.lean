/-
SPDX-License-Identifier: Apache-2.0
A concrete triangle-free countergraph on three successors after a positive
countable core. It is pulled back along a path coding of the original ordinal
alphabet; no order embedding or full-rank image assumption is made.
-/
import W19ThreeOuterExtraction
import W19FourCoreNegative
namespace W19ThreeOuterNegative
open Ordinal Set W19FreedomBounds W19FreedomProgram W19MarkedForest W19FourLevelExtraction
open W19ThreeOuterBudget W19SuffixAlphabet W19SuffixBudget W19ThreeOuterExtraction W19PhysicalPair W19PhysicalHeights
open W19FirstRunGraph W19CanonicalSchedule
universe u

theorem hits (δ : Ordinal.{0}) (hδ : 0 < δ) (c : Input δ → W1) (hi : Bottom c)
    (S : Set (V δ)) (hs : typeLT S = typeLT (V δ)) :
    ∃ x ∈ S, ∃ y ∈ S, Adj (vertex physicalCodes (encode3 c x)) (vertex physicalCodes (encode3 c y)) := by
  have hS := hs.trans (typeTower3 δ)
  let T := encode3 c '' S
  obtain ⟨a,_,p,ha⟩ := W19ThreeOuterExtraction.fixed_A δ hδ c hi S hS 0
  obtain ⟨b,q,u,z,gs,v,w,hq,hab,hu,hz,hv,hw,hc,hs',hg⟩ :=
    W19PairEmission.realize 5 a p (fun b q => W19FixedLengthPrograms.SeedSpec T b shapeB q)
      (W19ThreeOuterExtraction.fixed_B δ hδ c hi S hS)
  obtain ⟨hva,hpa⟩ := ha _ _ hv
  obtain ⟨hwb,hpb⟩ := hq _ _ hw
  subst a
  subst b
  have pat : Pattern v.1 w.1 := ⟨u,z,gs,hab,hu,hz,hpa,hpb,hc,hs',hg⟩
  have hEdge := W19FourCoreNegative.pattern_arc pat
  obtain ⟨x,hx,ex⟩ := v.2
  obtain ⟨y,hy,ey⟩ := w.2
  exact ⟨x,hx,y,hy,Or.inl (ex ▸ ey ▸ hEdge)⟩


end W19ThreeOuterNegative
