import CompactPhysicalPairRoot
import Mathlib.Data.Finset.Card

namespace Erdos132.SevenPinGeometry
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SixPinMeasurements (Chart)

theorem Cloud.pins_inside {A w} (c : Cloud A w) : c.pins⊆A := by
  intro x hx
  obtain ⟨i,_,eq⟩:=mem_map.mp hx
  exact eq ▸ c.inside i

theorem Cloud.seven {A w} (c : Cloud A w) : c.pins.card=7 := by
  classical
  simp [Cloud.pins]

/-- Extend any selected group of at most four outsiders to a single finite
chart, without changing any measured distances or first-star codes. -/
theorem Cloud.four_containing {A w} (c : Cloud A w) (size : 11≤A.card)
    {S : Finset Plane} (sub : S⊆A\c.pins) (short : S.card≤4) :
    ∃T : Finset Plane,S⊆T ∧ T⊆A\c.pins ∧ T.card=4 := by
  classical
  apply Finset.exists_subsuperset_card_eq sub short
  rw [Finset.card_sdiff_of_subset c.pins_inside,c.seven]
  omega

private theorem three_on_four :
    ∀a b : Fin 4,a≠b → ∃d : Fin 4,[a,b,d].Nodup ∧ [b,a,d].Nodup := by decide

private theorem two_more : ∀a : Fin 4,∃b d : Fin 4,[a,b,d].Nodup := by decide

theorem CompactPairRoot.cloud_star {A w} (g : CompactPairRoot w) (c : Cloud A w)
    (size : 11≤A.card) {x : Plane} (hx : x∈A\c.pins) : c.raw x∈g.graph.stars := by
  classical
  obtain ⟨T,all,sub,four⟩:=c.four_containing size (S:={x}) (by simpa using hx) (by simp)
  obtain ⟨q,f,_,covers,codes,_⟩:=c.local_chart T sub four
  obtain ⟨i,hi⟩:=covers x (all (mem_singleton_self x))
  obtain ⟨j,k,apart⟩:=two_more i
  have entered:=g.chart_star q f i j k apart
  rw [codes,hi] at entered
  rwa [g.sameStars]

theorem CompactPairRoot.cloud_pair {A w} (g : CompactPairRoot w) (c : Cloud A w)
    (size : 11≤A.card) {x y : Plane} (hx : x∈A\c.pins) (hy : y∈A\c.pins)
    (asc : c.raw x<c.raw y) : g.graph.edge (c.raw x) (c.raw y)=some (c.label x y).val := by
  classical
  have xy : x≠y:=fun eq=>by rw [eq] at asc;exact (lt_irrefl _ asc)
  have subpair : ({x,y} : Finset Plane)⊆A\c.pins:=by simpa using And.intro hx hy
  obtain ⟨T,all,sub,four⟩:=c.four_containing size subpair (by simp [xy])
  obtain ⟨q,f,_,covers,codes,labels⟩:=c.local_chart T sub four
  obtain ⟨i,hi⟩:=covers x (all (by simp))
  obtain ⟨j,hj⟩:=covers y (all (by simp))
  have ij : i≠j:=by intro eq;subst j;exact xy (hi.symm.trans hj)
  obtain ⟨k,apart,other⟩:=three_on_four i j ij
  have order : code q i<code q j:=by rwa [codes,codes,hi,hj]
  have joined:=g.chart_pair q f i j k apart other order
  simpa only [codes,labels,hi,hj] using joined

theorem Cloud.codes_injective {A w} (c : Cloud A w) (size : 11≤A.card)
    (few : (spectrum c.pins).card≤4) :
    Set.InjOn c.raw (↑(A\c.pins) : Set Plane) := by
  classical
  intro x hx y hy same
  by_contra xy
  have subpair : ({x,y} : Finset Plane)⊆A\c.pins:=by
    change x∈A\c.pins at hx
    change y∈A\c.pins at hy
    simpa using And.intro hx hy
  obtain ⟨T,all,sub,four⟩:=c.four_containing size subpair (by simp [xy])
  obtain ⟨q,_,pins,covers,codes,_⟩:=c.local_chart T sub four
  obtain ⟨i,hi⟩:=covers x (all (by simp))
  obtain ⟨j,hj⟩:=covers y (all (by simp))
  have inj:=codes_distinct q (by rw [pins];exact c.seven) (by rwa [pins])
  have ij : i=j:=inj (by simpa only [codes,hi,hj] using same)
  subst j
  exact xy (hi.symm.trans hj)

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.CompactPairRoot.cloud_star
#print axioms Erdos132.SevenPinGeometry.CompactPairRoot.cloud_pair
#print axioms Erdos132.SevenPinGeometry.Cloud.codes_injective
