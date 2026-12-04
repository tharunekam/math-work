/- SPDX-License-Identifier: Apache-2.0
A globally ordered pair of actual members of each full W4 subset, with
all unmarked physical leaves, two specified pruned shapes, and 13 runs.
-/
import W19PairEmission
import W19FixedLengthPrograms
namespace W19PhysicalPair
open W19FreedomProgram W19EmissionBlocks W19MarkedForest W19FourLevelExtraction
open Ordinal W19FreedomBounds W19FixedLengthPrograms
structure Pattern (x y : W4) where
  u : List Token
  z : List Token
  gs : List Block
  orient : x.len < y.len
  firstA : Initial (false,u)
  firstB : Initial (true,z)
  paintedA : m4.paint x (proj false ((false,u)::(true,z)::gs)) (some shapeA)
  paintedB : m4.paint y (proj true ((false,u)::(true,z)::gs)) (some shapeB)
  chron : Chron x.len y.len x.len ((false,u)::(true,z)::gs)
  sides : gs.map Prod.fst = shape 5
  controlled : ∀ g ∈ gs, Controlled g

theorem full_pair (S : Set W4) (hS : typeLT S = α 4) :
    ∃ x ∈ S, ∃ y ∈ S, Nonempty (Pattern x y) := by
  obtain ⟨a,_,p,ha⟩ := fixed_A S hS 0
  obtain ⟨b,q,u,z,gs,v,w,hq,hab,hu,hz,hv,hw,hc,hs,hg⟩ :=
    W19PairEmission.realize 5 a p (fun b q => SeedSpec S b shapeB q) (fixed_B S hS)
  obtain ⟨hva,hpa⟩ := ha _ _ hv
  obtain ⟨hwb,hpb⟩ := hq _ _ hw
  subst a
  subst b
  exact ⟨v,v.2,w,w.2,⟨⟨u,z,gs,hab,hu,hz,hpa,hpb,hc,hs,hg⟩⟩⟩
end W19PhysicalPair
