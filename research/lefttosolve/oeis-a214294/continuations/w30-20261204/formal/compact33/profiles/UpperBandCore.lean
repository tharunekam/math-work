import UpperSpill

set_option maxHeartbeats 150000

/-! Small physical band core, independent of the nine/eleven/sixteen-stage
history assembly. Explicit witness arguments avoid expensive definitional unfolding. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection

def bandCover (F : Family) (lo hi : Nat) : Tile := upperCovered F hi \ upperCovered F lo

theorem upper_mono (F : Family) {lo hi : Nat} (le : lo ≤ hi) : upperCovered F lo ⊆ upperCovered F hi := by
  intro p used
  obtain ⟨i,j,a,b,irow,jcol,ha,hb,chosen,cell⟩ := (upper_witness F lo p).mp used
  exact (upper_witness F hi p).mpr ⟨i,j,a,b,Nat.lt_of_lt_of_le irow le,jcol,ha,hb,chosen,cell⟩

theorem band_witness {F : Family} (valid : IsPacking 33 F) (lo hi : Nat) (p : Cell) :
    p∈bandCover F lo hi ↔ ∃ i j a b : Nat, Nat.le lo i ∧ Nat.lt i hi ∧ Nat.lt j 31 ∧ Nat.le a 1 ∧ Nat.le b 1 ∧
      vCells i j a b∈F ∧ p∈vCells i j a b := by
  change p∈upperCovered F hi \ upperCovered F lo ↔ _
  constructor
  · intro member
    obtain ⟨high,old⟩ := Finset.mem_sdiff.mp member
    obtain ⟨i,j,a,b,up,col,ha,hb,chosen,pt⟩ := (upper_witness F hi p).mp high
    have lower : Nat.le lo i := Nat.le_of_not_lt (fun tooEarly =>
      old ((upper_witness F lo p).mpr ⟨i,j,a,b,tooEarly,col,ha,hb,chosen,pt⟩))
    exact ⟨i,j,a,b,lower,up,col,ha,hb,chosen,pt⟩
  · rintro ⟨i,j,a,b,lower,up,col,ha,hb,chosen,pt⟩
    have clear : Disjoint (vCells i j a b) (upperCovered F lo) :=
      lower_tile_disjoint (k:=lo) (i:=i) (j:=j) (a:=a) (b:=b) valid ha hb lower chosen
    exact Finset.mem_sdiff.mpr ⟨(upper_witness F hi p).mpr ⟨i,j,a,b,up,col,ha,hb,chosen,pt⟩,
      fun prior => Finset.disjoint_left.mp clear pt prior⟩

end CapDP.UpperChart
