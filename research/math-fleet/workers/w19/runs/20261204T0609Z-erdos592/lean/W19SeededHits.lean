/- SPDX-License-Identifier: Apache-2.0
Assemble two independent-seed programs directly on the real source
subset, with no injectivity, order, or fullness assumptions on its code.
-/
import W19IndependentSeed
import W19CountableLevelInterface
namespace W19SeededHits
universe u
open Ordinal Set W19FreedomProgram W19FourLevelExtraction W19MarkedForest W19FirstRunGraph W19PhysicalHeights
open W19SeededSchedule

def Cert {V : Type} (key : V → ℕ) (word : V → W4) (S : Set V) (a : ℕ) {n : ℕ}
    (sh : Shape 4) (p : Program S n) : Prop :=
  ∀ ts x, p.Runs ts x → key x.1=a ∧ m4.paint (word x.1) ts (some sh)

theorem hits {V : Type} (key : V → ℕ) (word : V → W4) (S : Set V)
    (left : ∃ a, ∃ p : Program S 7, Cert key word S a shapeA p)
    (right : ∀ t, ∃ b>t, ∃ q : Program S 6, Cert key word S b shapeB q) :
    ∃ x∈S, ∃ y∈S, Adj (vertex (key x) physicalCodes (word x)) (vertex (key y) physicalCodes (word y)) := by
  obtain ⟨a,p,ha⟩ := left
  obtain ⟨b,q,u,z,gs,v,w,hq,hab,hu,hz,hv,hw,hc,hs,hg⟩ :=
    W19PairEmission.realize 5 a p (fun b q => Cert key word S b shapeB q) right
  obtain ⟨hva,hpa⟩ := ha _ _ hv
  obtain ⟨hwb,hpb⟩ := hq _ _ hw
  subst a; subst b
  exact ⟨v,v.2,w,w.2,Or.inl (W19IndependentSeed.arc ⟨u,z,gs,hab,hu,hz,hpa,hpb,hc,hs,hg⟩)⟩

theorem neg_of_programs {V : Type} [LinearOrder V] [WellFoundedLT V]
    (d : Ordinal.{0}) (hV : typeLT V = ω^(ω^d)) (key : V → ℕ) (word : V → W4)
    (H : ∀ S : Set V, typeLT S=typeLT V →
      (∃ a, ∃ p : Program S 7, Cert key word S a shapeA p) ∧
      (∀ t, ∃ b>t, ∃ q : Program S 6, Cert key word S b shapeB q)) :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} d))
       ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} d)) 3 := by
  apply W19CountableLevelInterface.negative_of_hits d hV
    (fun v => vertex (key v) physicalCodes (word v))
  intro S hs
  exact hits key word S (H S hs).1 (H S hs).2
end W19SeededHits
