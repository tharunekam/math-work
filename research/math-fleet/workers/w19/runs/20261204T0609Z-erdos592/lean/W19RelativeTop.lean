/-
SPDX-License-Identifier: Apache-2.0
Extract a real program of prescribed upper seed and full physical word
from a large original fiber. The seed is independent of the word length.
-/
import W19RelativeLayer
import W19ThinTop
import W19SeededHits
namespace W19RelativeTop
open Ordinal Set W19RelativeTree W19MarkedForest W19FourLevelExtraction W19FreedomProgram
open W19RelativeLayer W19LimitAlphabetSum W19SeededHits
universe u

theorem select {A : Type} [LinearOrder A] [WellFoundedLT A] {f : ℕ → Tree A}
    (e : Leaf (.thin f) → W4) (lo hi : Ordinal.{0}) (hl : 0<lo) (lh : lo<hi)
    (pl : IsPrincipal (·+·) lo) (ph : IsPrincipal (·+·) hi)
    (model : budget m4 e lo) (small : ∀ i,typeLT (Leaf (f i))<hi)
    (S : Set (Leaf (.thin f))) (large : hi ≤ typeLT S) (sh : Shape 4) (good : Proper 7 4 sh) :
    ∀ t, ∃ i>t, ∃ p : Program S (weight 4 sh), Cert (fun x => key x) e S i sh p := by
  intro t
  obtain ⟨i,hi',hrow⟩ := W19ThinTop.fresh_fiber (Z := fun i => Leaf (f i)) S lo hi hl lh pl ph large small t
  let T : Set (Leaf (.thin f)) := {x | x∈S ∧ key x=i}
  have hT : lo≤typeLT T := hrow.trans_eq (W19PinningLimit.type_subtype_filter S (fun x => key x=i))
  obtain ⟨q,hq⟩ := model sh good T hT
  let incl : T → S := fun x => ⟨x.1,x.2.1⟩
  refine ⟨i,hi',q.map incl,?_⟩
  intro ts x hx
  obtain ⟨y,hy,rfl⟩ := Program.runs_map hx
  exact ⟨y.2.2,hq _ _ hy⟩

theorem negative {A : Type} [LinearOrder A] [WellFoundedLT A] {f : ℕ → Tree A}
    (d : Ordinal.{0}) (ht : typeLT (Leaf (.thin f)) = ω^(ω^d)) (e : Leaf (.thin f) → W4)
    (lo : Ordinal.{0}) (hl : 0<lo) (lh : lo<ω^(ω^d)) (pl : IsPrincipal (·+·) lo)
    (model : budget m4 e lo) (small : ∀ i,typeLT (Leaf (f i))<ω^(ω^d)) :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} d))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} d)) 3 := by
  apply W19SeededHits.neg_of_programs d ht (fun x => key x) e
  intro S hs
  have large := (hs.trans ht).ge
  have useShape := select e lo _ hl lh pl (Ordinal.isPrincipal_add_omega0_opow _) model small S large
  obtain ⟨a,_,p,hp⟩ := useShape shapeA properA 0
  exact ⟨⟨a,p,hp⟩,useShape shapeB properB⟩
end W19RelativeTop
