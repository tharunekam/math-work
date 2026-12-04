import UpperSeam

set_option maxHeartbeats 150000

/-! Recovery of every upper overhang cell from the two physical half histories. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (absCol absAnchor absArm world width chart)

theorem upper_witness (F : Family) (h : Nat) (p : Cell) :
    p∈upperCovered F h ↔ ∃ i j a b : Nat, i<h ∧ j<31 ∧ a≤1 ∧ b≤1 ∧
      vCells i j a b∈F ∧ p∈vCells i j a b := by
  constructor
  · intro hit
    obtain ⟨j,hj,part⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨g,legal,chosen,cell⟩ := (mem_poolCover ..).mp part
    obtain ⟨i,hi,a,b,rfl⟩ := legal_origin legal
    rw [stamp_tile] at chosen cell
    exact ⟨i,j,bitValue a,bitValue b,hi,Finset.mem_range.mp hj,bit_le a,bit_le b,chosen,cell⟩
  · rintro ⟨i,j,a,b,hi,hj,ha,hb,tile,cell⟩
    exact CapDP.LowerPhysical.shape_in_upper hi (by omega) ha hb tile cell

theorem chart_upper_image {F : Family} {rev : Bool} {r c : Nat}
    (hit : (r,c)∈upperCovered (family F rev) 16) :
    (r,absCol rev c)∈upperCovered F 16 := by
  obtain ⟨i,j,a,b,hi,hj,ha,hb,chosen,cell⟩ := (upper_witness ..).mp hit
  have original := CapDP.LowerPhysical.chart_tile_image chosen
  have eq := CapDP.LowerPhysical.shape_image 0 rev i j a b (by omega) ha hb
  have pt : world 0 rev (r,c)∈(vCells i j a b).image (world 0 rev) :=
    Finset.mem_image.mpr ⟨_,cell,rfl⟩
  rw [eq] at original pt
  have col : absAnchor rev j<31 := by
    cases rev
    · exact hj
    · change 30-j<31
      omega
  have arm : absArm rev b≤1 := by
    cases rev
    · exact hb
    · exact Nat.sub_le 1 b
  apply (upper_witness ..).mpr
  refine ⟨i,absAnchor rev j,a,absArm rev b,hi,col,ha,arm,?_,?_⟩
  · simpa only [Nat.zero_add] using original
  · simpa only [world,Nat.zero_add] using pt

theorem split_upper (F : Family) (r c : Nat) (hc : c<33) :
    (r,c)∈upperCovered F 16 ↔ (r,c)∈upperCovered (family F false) 16 ∨
      (r,32-c)∈upperCovered (family F true) 16 := by
  constructor
  · intro hit
    obtain ⟨i,j,a,b,hi,hj,ha,hb,chosen,point⟩ := (upper_witness ..).mp hit
    by_cases left : j<16
    · left
      have mapped : vCells i j a b∈family F false := by
        apply CapDP.LowerPhysical.chart_tile (by omega) hj left ha hb
        simpa only [Nat.zero_add,absAnchor,absArm,Bool.false_eq_true,↓reduceIte] using chosen
      exact CapDP.LowerPhysical.shape_in_upper hi (by omega) ha hb mapped point
    · right
      have arm : 1-b≤1 := by omega
      have mapped : vCells i (30-j) a (1-b)∈family F true := by
        apply CapDP.LowerPhysical.chart_tile (by omega) (by omega) (by change 30-j<15; omega) ha arm
        simpa only [Nat.zero_add,absAnchor,absArm,↓reduceIte,show 30-(30-j)=j by omega,
          show 1-(1-b)=b by omega] using chosen
      apply CapDP.LowerPhysical.shape_in_upper hi (by omega) ha arm mapped
      have bounds := (mem_shape ha hb).mp point
      apply (mem_shape ha arm).mpr
      omega
  · rintro (west|east)
    · exact chart_upper_image west
    · have hit := chart_upper_image east
      simpa only [absCol,↓reduceIte,show 32-(32-c)=c by omega] using hit

theorem half_upper (F : Family) (rev : Bool) (r c : Nat) (hc : c<width rev) :
    (r,c)∈upperCovered (family F rev) 16 ↔ (r,absCol rev c)∈upperCovered F 16 := by
  constructor
  · exact chart_upper_image
  · intro hit
    cases rev
    · have cc : c<16 := hc
      rcases (split_upper F r c (by omega)).mp hit with west|east
      · exact west
      · have lim := bound_column (CapDP.LowerPhysical.upper_subset _ _ east)
        change 32-c<15+2 at lim
        omega
    · have cc : c<15 := hc
      rcases (split_upper F r (32-c) (by omega)).mp hit with west|east
      · have lim := bound_column (CapDP.LowerPhysical.upper_subset _ _ west)
        change 32-c<16+2 at lim
        omega
      · simpa only [show 32-(32-c)=c by omega] using east

theorem registered_spill {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c<width rev) :
    emitted (Finset.range 16) (state valid rev c) (grp valid rev c) =
      actualMask F 16 (absCol rev c) := by
  have h := emitted_eq_actualMask (validSide valid rev) 16 c
  change emitted (Finset.range 16) (state valid rev c) (grp valid rev c) =
    actualMask (family F rev) 16 c at h
  rw [h]
  ext r
  rw [mem_actualMask,mem_actualMask,half_upper F rev r c hc]

theorem seam_spill {F : Family} (valid : IsPacking 33 F) :
    ((finish valid false).now∪(finish valid true).next) \ Finset.range 16 = actualMask F 16 16 ∧
    ((finish valid false).next∪(finish valid true).now) \ Finset.range 16 = actualMask F 16 17 := by
  constructor
  · ext r
    rw [Finset.mem_sdiff,Finset.mem_union,endpoint_first,endpoint_second,mem_actualMask,
      Finset.mem_range,not_lt]
    exact and_congr (split_upper F r 16 (by decide)).symm Iff.rfl
  · ext r
    rw [Finset.mem_sdiff,Finset.mem_union,endpoint_second,endpoint_first,mem_actualMask,
      Finset.mem_range,not_lt]
    exact and_congr (split_upper F r 17 (by decide)).symm Iff.rfl

end CapDP.UpperChart
