/- SPDX-License-Identifier: Apache-2.0 -/
import W19BlockResidual
import W19PentagonGeometry

/-! The first transfinite one-summand rank under an additional local
odd-cycle hypothesis, and a structural obstruction for the unrestricted case. -/
namespace W19PentagonObstruction
open Ordinal Set W19OmegaRows W19BlockResidual

abbrev Neighbors (g : SimpleGraph Carrier) (R : Set Carrier) (v : Carrier) :
    Set Carrier := R ∩ g.neighborSet v

def high (g : SimpleGraph Carrier) (R : Set Carrier) (n : ℕ) : Set Carrier :=
  {v | v ∈ R ∧ rank n ≤ typeLT (Neighbors g R v)}

/-- Vertices with uniformly small internal neighborhoods themselves form a
small set in any graph with no full independent copy in R. -/
theorem low_small (g : SimpleGraph Carrier) (R : Set Carrier) (n : ℕ)
    (noFull : ∀ I ⊆ R, g.IsIndepSet I → typeLT I ≠ target) :
    typeLT (R \ high g R n : Set Carrier) < target := by
  classical
  have : Countable Carrier := inferInstanceAs (Countable (Σ n : ℕ, Nest ℕ n))
  let L := R \ high g R n
  by_contra! h
  have hL : typeLT L = target := le_antisymm ((type_set_le _).trans_eq carrier_type) h
  have : Nonempty L := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hL]; exact opow_ne_zero _ omega0_ne_zero)
  let e : L ↪o Carrier := OrderEmbedding.subtype (· ∈ L)
  let graph := g.comap e
  have bound (v : L) : typeLT (graph.neighborSet v) ≤ rank n := by
    have hlow : ¬rank n ≤ typeLT (Neighbors g R v.val) :=
      fun large => v.property.2 ⟨v.property.1,large⟩
    let toAmbient (x : graph.neighborSet v) : Neighbors g R v.val :=
      ⟨x.val.val,x.val.property.1,x.property⟩
    exact (W19NeighborhoodPruning.monoBound toAmbient (fun _ _ hlt => hlt)).trans
      (le_of_not_ge hlow)
  obtain ⟨I,hi,hT⟩ := W19UniformRanks.independent_of_uniform omega0_ne_zero hL
    (rank_lt_target n) graph bound
  obtain ⟨hImage,hType⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g hi
  apply noFull (e '' I) _ hImage (hType.trans (hT.trans hL))
  rintro x ⟨z,_,rfl⟩
  exact z.property.1

/-- A surviving suborder with a rank threshold for block fusion has a full
set of centers. For each edge between its centers, a full suborder consists
entirely of opposite vertices of induced pentagons on that exact edge. -/
theorem pentagon_centers (g : SimpleGraph Carrier) (triangleFree : g.CliqueFree 3)
    (S : Set Carrier) (hS : typeLT S = target)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ target) :
    ∃ W ⊆ S, typeLT W = target ∧
      ∀ v ∈ W, ∀ w ∈ W, g.Adj v w →
        ∃ T ⊆ S, typeLT T = target ∧ ∀ y ∈ T,
          ∃ f : (SimpleGraph.cycleGraph 5) ↪g g, f 0 = v ∧ f 1 = w ∧ f 3 = y ∧ Set.range f ⊆ S := by
  classical
  obtain ⟨R,hRS,hR,n,stop⟩ := localize g S hS noFull
  have small := low_small g R n (fun I hi => noFull I (hi.trans hRS))
  let W := R \ (R \ high g R n)
  have hW := W19NeighborhoodPruning.delete_small carrier_type R hR _ small
  have good {v : Carrier} (hv : v ∈ W) : rank n ≤ typeLT (Neighbors g R v) := by
    by_contra hn
    exact hv.2 ⟨hv.1,fun hg => hn hg.2⟩
  have antiSmall {v : Carrier} (hv : v ∈ W) :
      typeLT (residual g R (Neighbors g R v)) < target :=
    stop _ inter_subset_left (fun _ hx _ hy hne =>
      g.isIndepSet_neighborSet_of_triangleFree triangleFree v hx.2 hy.2 hne) (good hv)
  have two {v y : Carrier} (hy : y ∈ R) (bad : y ∉ residual g R (Neighbors g R v)) :
      ∃ z ∈ R, g.Adj v z ∧ g.Adj z y := by
    by_contra! no
    exact bad ⟨hy, fun z hz => no z hz.1 hz.2⟩
  refine ⟨W,fun _ h => hRS h.1,hW,?_⟩
  intro v hv w hw vw
  let T := (R \ residual g R (Neighbors g R v)) \ residual g R (Neighbors g R w)
  have hT := W19NeighborhoodPruning.delete_small carrier_type _
    (W19NeighborhoodPruning.delete_small carrier_type R hR _ (antiSmall hv)) _ (antiSmall hw)
  refine ⟨T,fun _ h => hRS h.1.1,hT,?_⟩
  intro y hy
  obtain ⟨a,ha,va,ay⟩ := two hy.1.1 hy.1.2
  obtain ⟨b,hb,wb,by'⟩ := two hy.1.1 hy.2
  obtain ⟨f,h0,h1,h2,h3,h4⟩ := W19PentagonGeometry.closed_walk g triangleFree vw wb by' ay.symm va.symm
  refine ⟨f,h0,h1,h3,?_⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact h0 ▸ hRS hv.1
  · exact h1 ▸ hRS hw.1
  · exact h2 ▸ hRS hb
  · exact h3 ▸ hRS hy.1.1
  · exact h4 ▸ hRS ha

/-- Forbidding both triangles and induced pentagons suffices for an
independent subset of the full first transfinite one-summand order type. -/
theorem independent_of_no_pentagon (g : SimpleGraph Carrier) (tri : g.CliqueFree 3)
    (noPentagon : IsEmpty ((SimpleGraph.cycleGraph 5) ↪g g))
    (S : Set Carrier) (hS : typeLT S = target) :
    ∃ I ⊆ S, g.IsIndepSet I ∧ typeLT I = target := by
  by_contra! no
  obtain ⟨W,hWS,hW,allEdges⟩ := pentagon_centers g tri S hS no
  apply no W hWS _ hW
  intro v hv w hw _ edge
  obtain ⟨T,_,hT,embed⟩ := allEdges v hv w hw edge
  have hasPoint : Nonempty T := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hT]; exact opow_ne_zero _ omega0_ne_zero)
  obtain ⟨y⟩ := hasPoint
  obtain ⟨f,_,_,_⟩ := embed y.val y.property
  exact noPentagon.false f

end W19PentagonObstruction
