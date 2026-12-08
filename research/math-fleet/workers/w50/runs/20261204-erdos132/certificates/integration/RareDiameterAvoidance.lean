import NearConvexRigidity
import NearPerfectConvex
import NearDiameterCore
import DiameterIndependentHalf

namespace Erdos132.RareDiameterAvoidance
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.DiameterIndependentHalf (Upper)
open Erdos132.FieldTables (avoids)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- The sites on some diameter form a strictly convex subset. If there is
at most one rare distance, at least two sites avoid every diameter. -/
theorem isolated_pair (A : Finset Plane) (D : ℝ) (many : 5≤A.card)
    (upper : Upper A D) (scarce : (rareDistances A).card≤1) :
    ∃ J⊆A, J.card=2 ∧ ∀ u∈J,∀ v∈A,dist u v≠D := by
  classical
  let E := Erdos132.DiametralSites.endpoints A D
  have ea : E⊆A := Finset.filter_subset _ _
  have cov (p : Plane) (hp : p∈E) : ∃ q∈E,dist p q=D := by
    obtain ⟨pA,q,qA,pq⟩ := Finset.mem_filter.mp hp
    exact ⟨q,Finset.mem_filter.mpr ⟨qA,p,pA,(dist_comm q p).trans pq⟩,pq⟩
  have strict : Erdos132.NearConvex.extreme E := by
    have ci := Erdos132.NearPerfectMatching.covered_convexIndependent
      (fun p hp q hq => upper p (ea hp) q (ea hq)) cov
    intro p hp
    simpa only [Finset.coe_erase] using
      (convexIndependent_set_iff_notMem_convexHull_sdiff.mp ci) p hp
  have two : 2≤(A\E).card := by
    have difference := Finset.card_sdiff_add_card_eq_card ea
    by_contra! tiny
    have close : A.card≤E.card+1 := by omega
    have yes := Erdos132.NearConvex.two_rare_almost_convex A E many ea close strict
    omega
  obtain ⟨J,sub,sz⟩ := Finset.exists_subset_card_eq two
  refine ⟨J,fun _ hj => (Finset.mem_sdiff.mp (sub hj)).1,sz,?_⟩
  intro u hu v hv equal
  obtain ⟨uA,out⟩ := Finset.mem_sdiff.mp (sub hu)
  exact out (Finset.mem_filter.mpr ⟨uA,v,hv,equal⟩)

private theorem join_isolates {A H J : Finset Plane} {D : ℝ}
    (ja : J⊆A) (sub : H⊆A\J) (safe : avoids H D)
    (isolated : ∀ u∈J,∀ v∈A,dist u v≠D) :
    J∪H⊆A ∧ (J∪H).card=J.card+H.card ∧ avoids (J∪H) D := by
  have ha : H⊆A := fun _ h => (Finset.mem_sdiff.mp (sub h)).1
  have both := Finset.union_subset ja ha
  have dis : Disjoint J H := Finset.disjoint_left.mpr fun _ hj hh =>
    (Finset.mem_sdiff.mp (sub hh)).2 hj
  refine ⟨both,Finset.card_union_of_disjoint dis,?_⟩
  intro u hu v hv uv
  rcases Finset.mem_union.mp hu with uj|uh
  · exact isolated u uj v (both hv)
  rcases Finset.mem_union.mp hv with vj|vh
  · simpa only [dist_comm u v] using isolated v vj u (ha uh)
  · exact safe u uh v vh uv

/-- On 2m+3 sites, any configuration with at most one rare distance
has a diameter-free subset of m+3 sites. The two ambient isolates
are retained along with a majority of the remaining odd set. -/
theorem odd (A : Finset Plane) (D : ℝ) (m : ℕ) (hm : 3≤m) (size : A.card=2*m+3)
    (upper : Upper A D) (scarce : (rareDistances A).card≤1) :
    ∃ B⊆A, B.card=m+3 ∧ avoids B D := by
  obtain ⟨J,ja,js,isolated⟩ := isolated_pair A D (by omega) upper scarce
  have rest : (A\J).card=2*m+1 := by rw [Finset.card_sdiff_of_subset ja,js,size]; omega
  have sub : A\J⊆A := Finset.sdiff_subset
  obtain ⟨H,hs,sz,safe⟩ := Erdos132.NearDiameterCore.all_near_cards hm sub
    size.le rest upper scarce
  obtain ⟨ba,count,free⟩ := join_isolates ja hs safe isolated
  exact ⟨J∪H,ba,by omega,free⟩

/-- On 2m+2 sites, the two ambient isolates and half of the remaining
even set give a strict diameter-free majority. -/
theorem even (A : Finset Plane) (D : ℝ) (m : ℕ) (many : 5≤A.card)
    (size : A.card=2*m+2) (positive : 0<D) (upper : Upper A D)
    (scarce : (rareDistances A).card≤1) :
    ∃ B⊆A, B.card=m+2 ∧ avoids B D := by
  obtain ⟨J,ja,js,isolated⟩ := isolated_pair A D many upper scarce
  have rest : (A\J).card=2*m := by rw [Finset.card_sdiff_of_subset ja,js,size]; omega
  have sub : A\J⊆A := Finset.sdiff_subset
  obtain ⟨Q,qs,wide,safe⟩ := Erdos132.DiameterIndependentHalf.even_half positive
    (fun u hu v hv => upper u (sub hu) v (sub hv)) rest
  obtain ⟨H,hq,sz⟩ := Finset.exists_subset_card_eq wide
  have hf : avoids H D := fun x hx y hy => safe x (hq hx) y (hq hy)
  obtain ⟨ba,count,free⟩ := join_isolates ja (hq.trans qs) hf isolated
  exact ⟨J∪H,ba,by omega,free⟩

end Erdos132.RareDiameterAvoidance
#print axioms Erdos132.RareDiameterAvoidance.isolated_pair
#print axioms Erdos132.RareDiameterAvoidance.odd
#print axioms Erdos132.RareDiameterAvoidance.even
