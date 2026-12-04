/-
SPDX-License-Identifier: Apache-2.0
A concrete triangle-free countergraph on three successors after a positive
countable core. It is pulled back along a path coding of the original ordinal
alphabet; no order embedding or full-rank image assumption is made.
-/
import W19ThreeOuterExtraction
import W19TreeBottom
import W19FourCoreNegative
import W19CountableLevelInterface
import W19CountableDownlift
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


theorem negative_lift (δ : Ordinal.{0}) (hδ : 0 < δ) (hd : δ.card ≤ Cardinal.aleph0) :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} (δ+3)))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} (δ+3))) 3 := by
  obtain ⟨e,he⟩ := W19TreeBottom.exists_bottom δ hd
  apply W19CountableLevelInterface.negative_of_hits (δ+3) (V := V δ) (typeTower3 δ)
    (fun w => vertex physicalCodes (encode3 e w))
  exact hits δ hδ e he

/-- The arbitrary-universe conclusion excludes the zero prefix explicitly. -/
theorem negative (δ : Ordinal.{u}) (hδ : 0 < δ) (hd : δ.card ≤ Cardinal.aleph0) :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (δ+3)))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (δ+3))) 3 := by
  obtain ⟨d,hc,eq⟩ := W19CountableDownlift.exists_small δ hd
  have dp : 0 < d := by
    apply pos_iff_ne_zero.mpr
    intro dz
    rw [dz,Ordinal.lift_zero] at eq
    exact hδ.ne' eq.symm
  simpa only [Ordinal.lift_add,Ordinal.lift_ofNat,eq] using negative_lift.{u} d dp hc

end W19ThreeOuterNegative
