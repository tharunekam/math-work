import LowerBandChart

set_option maxHeartbeats 150000


/-! Read the two boundary columns of a registered lower half in both scan
orientations. Local lower coordinates use rows 0..16. -/
namespace CapDP.LowerBandChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.BitTransfer

theorem transpose_mem {F : Family} {rev : Bool} {i j a b : Nat} (ha : a≤1) (hb : b≤1) :
    vCells j i b a∈rotated F rev ↔ vCells i j a b∈LowerPhysical.normalized F rev := by
  constructor
  · intro mem
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp mem
    have sub := Symmetry.legal_subset (LowerPhysical.chart_legal hs)
    have twice := Symmetry.image_twice Symmetry.transpose sub
    rw [eq] at twice
    change (vCells j i b a).image Symmetry.transposePoint=s at twice
    rw [Symmetry.transpose_shape j i b a hb ha] at twice
    exact twice.symm ▸ hs
  · intro mem
    exact Finset.mem_image.mpr ⟨_,mem,Symmetry.transpose_shape i j a b ha hb⟩

private theorem transpose_point {i j a b r c : Nat} (ha : a≤1) (hb : b≤1) :
    (c,r)∈vCells j i b a ↔ (r,c)∈vCells i j a b := by
  rw [mem_shape hb ha,mem_shape ha hb]
  tauto

private theorem original_row {F : Family} {rev : Bool} {i j a b : Nat} (ha : a≤1) (hb : b≤1)
    (mem : vCells i j a b∈LowerPhysical.normalized F rev) : i<15 := by
  have probe : (i+2,j+2*b)∈vCells i j a b := by
    apply (mem_shape ha hb).mpr
    omega
  have point : (i+2,j+2*b)∈covered (LowerPhysical.normalized F rev) := Finset.mem_biUnion.mpr ⟨_,mem,probe⟩
  have bound := normalized_row point
  omega

private theorem add_column {F : Family} {i j a b r c : Nat} (hi : i<15) (hj : j<31)
    (ha : a≤1) (hb : b≤1) (mem : vCells i j a b∈F) (point : (r,c)∈vCells i j a b) :
    (r,c)∈columnCover F 15 j := by
  have flag (x : Nat) (bound : x≤1) : bitValue (decide (x=1))=x := by
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> decide
  have eq : stamp j (tile i (decide (a=1)) (decide (b=1)))=vCells i j a b := by
    rw [stamp_tile,flag _ ha,flag _ hb]
  exact (mem_poolCover ..).mpr ⟨_,legal_tile_in_column 15 33 i j _ _ hi (by omega),eq.symm ▸ mem,eq.symm ▸ point⟩

theorem prefix_columns (F : Family) (rev : Bool) (j r c : Nat) (limit : j≤31) :
    (c,r)∈upperCovered (rotated F rev) j ↔
      ∃ z<j, (r,c)∈columnCover (LowerPhysical.normalized F rev) 15 z := by
  constructor
  · intro h
    obtain ⟨z,i,b,a,early,_,hb,ha,chosen,cell⟩ := (UpperChart.upper_witness ..).mp h
    have original := (transpose_mem ha hb).mp chosen
    have below := original_row ha hb original
    exact ⟨z,early,add_column below (by omega) ha hb original ((transpose_point ha hb).mp cell)⟩
  · rintro ⟨z,early,point⟩
    obtain ⟨g,legal,selected,cell⟩ := (mem_poolCover ..).mp point
    obtain ⟨i,low,a,b,rfl⟩ := legal_origin legal
    rw [stamp_tile] at selected cell
    apply (UpperChart.upper_witness ..).mpr
    exact ⟨z,i,bitValue b,bitValue a,early,by omega,bit_le b,bit_le a,
      (transpose_mem (bit_le a) (bit_le b)).mpr selected,
      (transpose_point (bit_le a) (bit_le b)).mpr cell⟩

theorem prefix_ages {F : Family} (h : IsPacking 33 F) (rev : Bool) (j r : Nat) (limit : j≤31) :
    ((j,r)∈upperCovered (rotated F rev) j ↔
      r∈(LowerPhysical.lag h rev j 2).last ∪ (LowerPhysical.lag h rev j 1).middle) ∧
    ((j+1,r)∈upperCovered (rotated F rev) j ↔ r∈(LowerPhysical.lag h rev j 1).last) := by
  have two := aged_hit (LowerPhysical.normalizedValid h rev) 15 j 2 0 r (by decide)
  have one := aged_hit (LowerPhysical.normalizedValid h rev) 15 j 1 0 r (by decide)
  have far := aged_hit (LowerPhysical.normalizedValid h rev) 15 j 1 1 r (by decide)
  change r∈(LowerPhysical.lag h rev j 2).last ↔ 2≤j ∧
    (r,j)∈columnCover (LowerPhysical.normalized F rev) 15 (j-2) at two
  change r∈(LowerPhysical.lag h rev j 1).middle ↔ 1≤j ∧
    (r,j)∈columnCover (LowerPhysical.normalized F rev) 15 (j-1) at one
  change r∈(LowerPhysical.lag h rev j 1).last ↔ 1≤j ∧
    (r,j+1)∈columnCover (LowerPhysical.normalized F rev) 15 (j-1) at far
  rw [prefix_columns F rev j r j limit,prefix_columns F rev j r (j+1) limit,Finset.mem_union]
  constructor
  · constructor
    · rintro ⟨z,early,point⟩
      have upto := (column_hit_bounds point).2.2
      rcases (show z=j-2 ∧ 2≤j ∨ z=j-1 ∧ 1≤j by omega) with ⟨rfl,room⟩|⟨rfl,room⟩
      · exact Or.inl (two.mpr ⟨room,point⟩)
      · exact Or.inr (one.mpr ⟨room,point⟩)
    · rintro (mem|mem)
      · obtain ⟨room,point⟩ := two.mp mem
        exact ⟨j-2,by omega,point⟩
      · obtain ⟨room,point⟩ := one.mp mem
        exact ⟨j-1,by omega,point⟩
  · constructor
    · rintro ⟨z,early,point⟩
      have upto := (column_hit_bounds point).2.2
      have eq : z=j-1 := by omega
      exact far.mpr ⟨by omega,eq ▸ point⟩
    · intro mem
      obtain ⟨room,point⟩ := far.mp mem
      exact ⟨j-1,by omega,point⟩

theorem input_horizontal {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) (limit : j≤31) :
    (0∈inputCells F rev j w r ↔ r∈(LowerPhysical.state h rev j).first) ∧
    (1∈inputCells F rev j w r ↔ r∈(LowerPhysical.state h rev j).second) := by
  obtain ⟨first,second⟩ := prefix_ages h rev j r limit
  have atDigit (k : Nat) (small : k<2) : k∈inputCells F rev j w r ↔
      (j+k,r)∈upperCovered (rotated F rev) j ∨ r∈LowerPhysical.pre F rev (j+k) := by
    simp only [inputCells,Finset.mem_union,BandChart.mem_inherited,mem_actualMask,
      Finset.mem_filter,overlay,Finset.mem_range]
    have bound : k<w+2 := by omega
    have lower : j≤j+k := by omega
    simp [small,bound,lower]
  constructor
  · rw [atDigit 0 (by decide),Nat.add_zero,first]
    exact or_comm.trans Finset.mem_union.symm
  · rw [atDigit 1 (by decide),second]
    exact or_comm.trans Finset.mem_union.symm

noncomputable def rowCells {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) : Rows :=
  BandChart.full (BandChart.state (rotatedValid h rev) j w r)
    (BandChart.grp (rotatedValid h rev) j w r) (BandChart.inherited (rotated F rev) j r) ∪
    overlay F rev j w r

theorem row_cells {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r x : Nat) (size : x<w+2)
    (limit : j+w≤31) : x∈rowCells h rev j w r ↔
      (j+x,r)∈upperCovered (rotated F rev) (j+w) ∨ r∈LowerPhysical.pre F rev (j+x) := by
  simp only [rowCells,Finset.mem_union,BandChart.exact_full (rotatedValid h rev) j w x r limit,
    overlay,Finset.mem_filter,Finset.mem_range,size,true_and]

theorem output_horizontal {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) (limit : j+w≤31) :
    (w∈rowCells h rev j w r ↔ r∈(LowerPhysical.state h rev (j+w)).first) ∧
    (w+1∈rowCells h rev j w r ↔ r∈(LowerPhysical.state h rev (j+w)).second) := by
  obtain ⟨first,second⟩ := prefix_ages h rev (j+w) r limit
  constructor
  · rw [row_cells h rev j w r w (by omega) limit,first]
    exact or_comm.trans Finset.mem_union.symm
  · rw [row_cells h rev j w r (w+1) (by omega) limit,←Nat.add_assoc,second]
    exact or_comm.trans Finset.mem_union.symm

theorem finalized {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r x : Nat)
    (within : j+w≤LowerPhysical.width rev) (row : r<17) (col : x<w) :
    x∈rowCells h rev j w r ↔ LowerPhysical.world 16 rev (r,j+x)∈covered F := by
  have bound : LowerPhysical.width rev≤16 := by cases rev <;> decide
  rw [row_cells h rev j w r x (by omega) (by omega),LowerPhysical.physical_column h rev r (j+x) (by omega)]
  have prefixCoverage := (upper_ages (rotatedValid h rev) (j+w) r (j+x)).trans
    (core_ages (rotatedValid h rev) (j+w) r (j+x) (by omega)).symm
  rw [prefixCoverage,rotated_covered]
  simp only [LowerPhysical.pre,Finset.mem_filter,Finset.mem_range,row,true_and]
  exact or_comm

theorem finalized_missing {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r x : Nat)
    (within : j+w≤LowerPhysical.width rev) (row : r<17) (col : x<w) :
    x∉rowCells h rev j w r ↔ r∈LowerPhysical.holeRows F rev (j+x) := by
  have bound : LowerPhysical.width rev≤16 := by cases rev <;> decide
  have coord : LowerPhysical.absCol rev (j+x)<33 := by cases rev <;> simp [LowerPhysical.absCol] <;> omega
  have on : LowerPhysical.world 16 rev (r,j+x)∈board 33 := mem_board.mpr ⟨by change 16+r<33;omega,coord⟩
  simp only [finalized h rev j w r x within row col,LowerPhysical.holeRows,Finset.mem_filter,Finset.mem_range,
    row,true_and,holes,Finset.mem_sdiff,on]

theorem encoded_row {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) :
    encode (inputCells F rev j w r) ||| encode (padCells F rev j w r) |||
      encode (BandChart.state (rotatedValid h rev) j w r).now |||
      encode (BandChart.grp (rotatedValid h rev) j w r).first = encode (rowCells h rev j w r) := by
  repeat rw [←encode_or]
  apply congrArg encode
  rw [pad_partition]
  ext x
  simp only [Finset.mem_union,rowCells,BandChart.full]
  tauto

end CapDP.LowerBandChart
