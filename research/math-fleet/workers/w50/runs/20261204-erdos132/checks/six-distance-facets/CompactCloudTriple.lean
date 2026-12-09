import CompactCloudEdges

namespace Erdos132.SevenPinGeometry
open Finset
open Erdos132.ScarceColourCover (Plane)
open Erdos132.PackedSubword (Realizes)

theorem Cloud.triple {A w} (c : Cloud A w) (large : 11≤A.card)
    {x y z : Plane} (hx : x∈A\c.pins) (hy : y∈A\c.pins) (hz : z∈A\c.pins)
    (xy : c.raw x<c.raw y) (yz : c.raw y<c.raw z) :
    Realizes 10 5 (observerWord 10 w (c.raw x) (c.raw y) (c.raw z)
      (c.label x y).val (c.label x z).val (c.label y z).val) := by
  classical
  have sep {u v : Plane} (a : c.raw u<c.raw v) : u≠v:=fun h=>by subst v;exact (lt_irrefl _ a)
  have ne1:=sep xy
  have ne2:=sep yz
  have ne3:=sep (xy.trans yz)
  have setIn : ({x,y,z} : Finset Plane)⊆A\c.pins:=by simpa using And.intro hx (And.intro hy hz)
  obtain ⟨T,inside,sub,four⟩:=c.four_containing large setIn (by simp [ne1,ne2,ne3])
  obtain ⟨q,formed,_,covers,codes,labels⟩:=c.local_chart T sub four
  obtain ⟨i,hi⟩:=covers x (inside (by simp))
  obtain ⟨j,hj⟩:=covers y (inside (by simp))
  obtain ⟨k,hk⟩:=covers z (inside (by simp))
  have ij : i≠j:=by intro eq;subst j;exact ne1 (hi.symm.trans hj)
  have jk : j≠k:=by intro eq;subst k;exact ne2 (hj.symm.trans hk)
  have ik : i≠k:=by intro eq;subst k;exact ne3 (hi.symm.trans hk)
  have formedWord:=observer_realizes q formed i j k (by simp [ij,jk,ik]) 10 (Or.inr (Or.inr rfl))
  simpa only [codes,labels,hi,hj,hk] using formedWord

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.Cloud.triple
