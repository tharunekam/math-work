import RareDiameterAvoidance
import NearConvexTwoExceptional
import PinnedIncidences

namespace Erdos132.RareDiameterAvoidance
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.DiameterIndependentHalf (Upper)
open Erdos132.FieldTables (avoids)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.DiametralSites (endpoints)
open Erdos132.PinnedIncidences (edges twice_multiplicity)
open scoped Classical

theorem endpoint_bound (A : Finset Plane) (D : ℝ) (pos : 0<D) :
    (endpoints A D).card≤2*pairMultiplicity A D := by
  classical
  have same : endpoints A D = (edges A D).image Prod.fst := by
    ext u
    constructor
    · intro h
      obtain ⟨ua,v,va,edge⟩ := Finset.mem_filter.mp h
      have ne : u≠v := by rintro rfl; exact pos.ne (by simpa using edge)
      exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨ua,va,ne⟩,edge⟩,rfl⟩
    · intro h
      obtain ⟨⟨u,v⟩,mem,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨off,edge⟩ := Finset.mem_filter.mp mem
      obtain ⟨ua,va,_⟩ := Finset.mem_offDiag.mp off
      exact Finset.mem_filter.mpr ⟨ua,v,va,edge⟩
  calc
    (endpoints A D).card = ((edges A D).image Prod.fst).card := congrArg Finset.card same
    _ ≤ (edges A D).card := Finset.card_image_le
    _ = 2*pairMultiplicity A D := twice_multiplicity A D

/-- On an even set, two absent diameter endpoints already force two rare
distances whenever all remaining sites are endpoints. Thus a one-rare
configuration has at least three diameter-isolated sites. -/
theorem even_isolated_triple (A : Finset Plane) (D : ℝ) (many : 5≤A.card)
    (even : A.card%2=0) (pos : 0<D) (upper : Upper A D)
    (scarce : (rareDistances A).card≤1) :
    ∃ J⊆A, J.card=3 ∧ ∀ u∈J,∀ v∈A,dist u v≠D := by
  classical
  let E := endpoints A D
  have ea : E⊆A := Finset.filter_subset _ _
  have diff := Finset.card_sdiff_add_card_eq_card ea
  have three : 3≤(A\E).card := by
    by_contra! small
    have big : 3≤E.card := by omega
    have near : A.card≤E.card+2 := by omega
    have cov (p : Plane) (hp : p∈E) : ∃ q∈E,dist p q=D := by
      obtain ⟨pa,q,qa,edge⟩ := Finset.mem_filter.mp hp
      exact ⟨q,Finset.mem_filter.mpr ⟨qa,p,pa,(dist_comm q p).trans edge⟩,edge⟩
    have strict : Erdos132.NearConvex.extreme E := by
      have ci := Erdos132.NearPerfectMatching.covered_convexIndependent
        (fun p hp q hq => upper p (ea hp) q (ea hq)) cov
      intro p hp
      simpa only [Finset.coe_erase] using
        (convexIndependent_set_iff_notMem_convexHull_sdiff.mp ci) p hp
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<E.card by omega)
    obtain ⟨v,hv,edge⟩ := cov u hu
    have ne : u≠v := by rintro rfl; exact pos.ne (by simpa using edge)
    have rare : D∈rareDistances A := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨ea hu,ea hv,ne⟩,edge⟩,
        pos,Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A D pos upper)⟩
    have count : E.card≤2*pairMultiplicity A D := endpoint_bound A D pos
    have yes := Erdos132.NearConvex.two_rare_even_two_outliers A E many even ea near strict rare
      (Or.inl (by omega))
    omega
  obtain ⟨J,sub,sz⟩ := Finset.exists_subset_card_eq three
  refine ⟨J,fun _ hj => (Finset.mem_sdiff.mp (sub hj)).1,sz,?_⟩
  intro u hu v hv equal
  obtain ⟨ua,out⟩ := Finset.mem_sdiff.mp (sub hu)
  exact out (Finset.mem_filter.mpr ⟨ua,v,hv,equal⟩)

/-- At every cardinality at least five, scarcity forces a diameter-free
set one larger than the rounded-up half of the configuration. -/
theorem rounded_half (A : Finset Plane) (D : ℝ) (many : 5≤A.card)
    (pos : 0<D) (upper : Upper A D) (scarce : (rareDistances A).card≤1) :
    ∃ B⊆A, B.card=(A.card+1)/2+1 ∧ avoids B D := by
  by_cases small : A.card≤8
  · have impossible := Erdos132.SmallCardinalities.five_through_eight A many small
    omega
  by_cases parity : A.card%2=0
  · have size : A.card=2*(A.card/2-1)+2 := by omega
    obtain ⟨B,sub,sz,free⟩ := Erdos132.RareDiameterAvoidance.even A D (A.card/2-1)
      many size pos upper scarce
    exact ⟨B,sub,by omega,free⟩
  · have size : A.card=2*(A.card/2-1)+3 := by omega
    obtain ⟨B,sub,sz,free⟩ := Erdos132.RareDiameterAvoidance.odd A D (A.card/2-1)
      (by omega) size upper scarce
    exact ⟨B,sub,by omega,free⟩

theorem two_rare_of_independence_cap (A : Finset Plane) (D : ℝ) (many : 5≤A.card)
    (pos : 0<D) (upper : Upper A D)
    (cap : ∀ B⊆A,avoids B D → B.card≤(A.card+1)/2) : 2≤(rareDistances A).card := by
  by_contra! few
  obtain ⟨B,sub,sz,free⟩ := rounded_half A D many pos upper (by omega)
  have := cap B sub free
  omega

end Erdos132.RareDiameterAvoidance
#print axioms Erdos132.RareDiameterAvoidance.endpoint_bound
#print axioms Erdos132.RareDiameterAvoidance.even_isolated_triple
#print axioms Erdos132.RareDiameterAvoidance.rounded_half
#print axioms Erdos132.RareDiameterAvoidance.two_rare_of_independence_cap
