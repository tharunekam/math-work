/-
SPDX-License-Identifier: Apache-2.0
A concrete triangle-free countergraph on every countable four-successor
core. It is pulled back along a leafwise coding of the original ordinal
alphabet; no order embedding or full-rank image assumption is made.
-/
import W19SuffixExtraction
import W19FourCoreNegative
import W19CountableLevelInterface
namespace W19SuffixNegative
open Ordinal Set W19FreedomBounds W19FreedomProgram W19MarkedForest W19FourLevelExtraction
open W19SuffixAlphabet W19SuffixBudget W19SuffixExtraction W19PhysicalPair W19PhysicalHeights
open W19FirstRunGraph W19CanonicalSchedule
universe u

theorem hits (δ : Ordinal.{0}) (hδ : 0 < δ) (c : Input δ → ℕ) (hi : Function.Injective c)
    (S : Set (V δ)) (hs : typeLT S = typeLT (V δ)) :
    ∃ x ∈ S, ∃ y ∈ S, Adj (vertex physicalCodes (encode c x)) (vertex physicalCodes (encode c y)) := by
  have hS := hs.trans (typeTower4 δ)
  let T := encode c '' S
  obtain ⟨a,_,p,ha⟩ := W19SuffixExtraction.fixed_A δ hδ c hi S hS 0
  obtain ⟨b,q,u,z,gs,v,w,hq,hab,hu,hz,hv,hw,hc,hs',hg⟩ :=
    W19PairEmission.realize 5 a p (fun b q => W19FixedLengthPrograms.SeedSpec T b shapeB q)
      (W19SuffixExtraction.fixed_B δ hδ c hi S hS)
  obtain ⟨hva,hpa⟩ := ha _ _ hv
  obtain ⟨hwb,hpb⟩ := hq _ _ hw
  subst a
  subst b
  have pat : Pattern v.1 w.1 := ⟨u,z,gs,hab,hu,hz,hpa,hpb,hc,hs',hg⟩
  have hEdge := W19FourCoreNegative.pattern_arc pat
  obtain ⟨x,hx,ex⟩ := v.2
  obtain ⟨y,hy,ey⟩ := w.2
  exact ⟨x,hx,y,hy,Or.inl (ex ▸ ey ▸ hEdge)⟩

theorem negative_lift (δ : Ordinal.{0}) (hδ : δ.card ≤ Cardinal.aleph0) :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} (δ + 4)))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} (δ + 4))) 3 := by
  by_cases hz : δ = 0
  · subst δ
    have e : (ω : Ordinal.{u}) ^ (4 : Ordinal.{u}) = (ω : Ordinal.{u}) ^ (4 : ℕ) := Ordinal.opow_natCast _ 4
    simpa only [zero_add,Ordinal.lift_ofNat,e] using W19FourCoreNegative.negative.{u}
  · obtain ⟨c,hi⟩ := input_code δ hδ
    apply W19CountableLevelInterface.negative_of_hits (δ+4) (V := V δ) (typeTower4 δ)
      (fun w => vertex physicalCodes (encode c w))
    exact hits δ (pos_iff_ne_zero.mpr hz) c hi

theorem negative (δ : Ordinal.{0}) (hδ : δ.card ≤ Cardinal.aleph0) :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (Ordinal.lift.{u} δ + 4)))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (Ordinal.lift.{u} δ + 4))) 3 := by
  simpa only [Ordinal.lift_add,Ordinal.lift_ofNat] using negative_lift.{u} δ hδ

theorem finite_negative (n : ℕ) (hn : 4 ≤ n) :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ n))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ n)) 3 := by
  let m := n-4
  have hm : m+4 = n := by dsimp [m]; omega
  have hcount : (m : Ordinal.{0}).card ≤ Cardinal.aleph0 := by
    exact (Ordinal.card_lt_aleph0.mpr (Ordinal.natCast_lt_omega0 m)).le
  have eq : (m : Ordinal.{u}) + 4 = (n : Ordinal.{u}) := by exact_mod_cast hm
  simpa only [Ordinal.lift_natCast,eq,Ordinal.opow_natCast] using negative.{u} (m : Ordinal.{0}) hcount

end W19SuffixNegative
