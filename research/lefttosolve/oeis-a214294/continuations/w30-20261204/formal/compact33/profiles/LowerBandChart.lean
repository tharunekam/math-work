import LowerBand
import BandChart
import LowerStack
import Symmetry

set_option maxHeartbeats 150000

/-! Rotate the registered residual half into the orientation of the row scan.
The fixed upper overhang and the incoming residual strip are disjoint from
all the new tile groups throughout an entire block of anchor columns. -/
namespace CapDP.LowerBandChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.BitTransfer

abbrev rotated (F : Family) (rev : Bool) :=
  Symmetry.transform Symmetry.transpose (LowerPhysical.normalized F rev)

abbrev rotatedValid {F : Family} (h : IsPacking 33 F) (rev : Bool) :=
  Symmetry.transform_packing Symmetry.transpose (LowerPhysical.normalizedValid h rev)

theorem rotated_covered (F : Family) (rev : Bool) (r c : Nat) :
    (c,r)∈covered (rotated F rev) ↔ (r,c)∈covered (LowerPhysical.normalized F rev) := by
  unfold rotated
  rw [Symmetry.covered_transform]
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hit,eq⟩ := Finset.mem_image.mp h
    change (j,i)=(c,r) at eq
    cases eq
    exact hit
  · intro hit
    exact Finset.mem_image.mpr ⟨(r,c),hit,rfl⟩

theorem normalized_row {F : Family} {rev : Bool} {r c : Nat}
    (hit : (r,c)∈covered (LowerPhysical.normalized F rev)) : r<17 := by
  obtain ⟨s,hs,point⟩ := Finset.mem_biUnion.mp hit
  obtain ⟨t,selected,rfl⟩ := (LowerPhysical.mem_chart ..).mp hs
  have anchor := selected.1
  have bounds := (mem_shape (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega)).mp point
  change 16+t.1.val<31 at anchor
  omega

theorem local_row {F : Family} {rev : Bool} {j u r : Nat}
    (hit : (u,r)∈covered (BandChart.normalized (rotated F rev) j)) : r<17 := by
  have p := LowerPhysical.chart_covered_image hit
  change (j+u,r)∈covered (rotated F rev) at p
  exact normalized_row ((rotated_covered ..).mp p)

/-- A selected V anchored at local row 15 or later would occupy row 17 or later. -/
theorem no_late_group {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat)
    (late : 15≤r) : BandChart.grp (rotatedValid h rev) j w r=emptyGroup := by
  let k := BandChart.chartValid (rotatedValid h rev) j
  have no (p : Cell) (hp : p∈columnCover (BandChart.normalized (rotated F rev) j) w r) : False := by
    obtain ⟨g,legal,chosen,_⟩ := (mem_poolCover ..).mp hp
    obtain ⟨i,_,b,q,rfl⟩ := legal_origin legal
    rw [stamp_tile] at chosen
    have probe : (i+2*bitValue b,r+2)∈vCells i r (bitValue b) (bitValue q) := by
      apply (mem_shape (bit_le b) (bit_le q)).mpr
      have bound := bit_le b
      omega
    have point : (i+2*bitValue b,r+2)∈covered (BandChart.normalized (rotated F rev) j) :=
      Finset.mem_biUnion.mpr ⟨_,chosen,probe⟩
    have bound := local_row point
    omega
  have empty (d : Nat) (hd : d<3) : lane (actualGroup k w r) d=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x mem
    have point := (mem_stamp_lane r (actualGroup k w r) x d hd).mpr mem
    rw [actualGroup_stamp] at point
    exact no _ point
  have h₀ : (actualGroup k w r).first=∅ := empty 0 (by decide)
  have h₁ : (actualGroup k w r).middle=∅ := empty 1 (by decide)
  have h₂ : (actualGroup k w r).last=∅ := empty 2 (by decide)
  change actualGroup k w r=emptyGroup
  have finish (t : CapDP.GeometryTransfer.Group) (a : t.first=∅) (b : t.middle=∅) (c : t.last=∅) :
      t=emptyGroup := by
    rcases t with ⟨x,y,z⟩
    dsimp only at a b c
    subst x
    subst y
    subst z
    rfl
  exact finish _ h₀ h₁ h₂

theorem physical_pool {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) (rr : r<17) :
    BandChart.grp (rotatedValid h rev) j w r∈groups (if r<15 then tilesAt w else []) := by
  by_cases early : r<15
  · have chosen := selected_mem (chosen_selection (BandChart.chartValid (rotatedValid h rev) j) w r)
    simpa only [BandChart.grp,actualGroup,columnTiles,if_pos (show r+3≤33 by omega),if_pos early] using chosen
  · rw [if_neg early,no_late_group h rev j w r (by omega)]
    simp [groups]

theorem start_empty {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w : Nat) :
    BandChart.state (rotatedValid h rev) j w 0=pending emptyGroup emptyGroup := by
  simp [BandChart.state,BandChart.lag,aged]

theorem finish_empty {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w : Nat) :
    BandChart.state (rotatedValid h rev) j w 17=pending emptyGroup emptyGroup := by
  change pending (BandChart.grp (rotatedValid h rev) j w 15)
      (BandChart.grp (rotatedValid h rev) j w 16)=pending emptyGroup emptyGroup
  rw [no_late_group h rev j w 15 (by decide),no_late_group h rev j w 16 (by decide)]

def overlay (F : Family) (rev : Bool) (j w r : Nat) : Rows :=
  (Finset.range (w+2)).filter fun x => r∈LowerPhysical.pre F rev (j+x)

theorem overlay_disjoint {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat)
    (limit : j+w≤31) : Disjoint (overlay F rev j w r)
      ((BandChart.state (rotatedValid h rev) j w r).now ∪
       (BandChart.grp (rotatedValid h rev) j w r).first) := by
  apply Finset.disjoint_left.mpr
  intro x above current
  have band := (BandChart.active_band (rotatedValid h rev) j w x r limit).mp current
  have transformed := LowerPhysical.upper_subset _ _ (Finset.mem_sdiff.mp band).1
  have residual := (rotated_covered ..).mp transformed
  have original := LowerPhysical.actual_chart_disjoint h residual
  have memPre := (Finset.mem_filter.mp above).2
  have upper := (mem_actualMask ..).mp (Finset.mem_filter.mp memPre).2
  exact original upper.1

def inputCells (F : Family) (rev : Bool) (j w r : Nat) : Rows :=
  BandChart.inherited (rotated F rev) j r ∪ ((overlay F rev j w r).filter fun x => x<2)

def padCells (F : Family) (rev : Bool) (j w r : Nat) : Rows :=
  (overlay F rev j w r).filter fun x => 2≤x

theorem input_bound (F : Family) (rev : Bool) (j w r : Nat) :
    ∀ x∈inputCells F rev j w r, x<2 := by
  intro x mem
  rcases Finset.mem_union.mp mem with old | pad
  · exact Finset.mem_range.mp (Finset.mem_filter.mp old).1
  · exact (Finset.mem_filter.mp pad).2

theorem encode_small (s : Rows) (small : ∀ x∈s, x<2) : encode s<4 := by
  have eq : s=(if 0∈s then {0} else ∅) ∪ (if 1∈s then {1} else ∅) := by
    ext x
    by_cases two : x<2
    · interval_cases x <;> by_cases a : 0∈s <;> by_cases b : 1∈s <;> simp [a,b]
    · have no : x∉s := fun mem => two (small x mem)
      have z : x≠0 := by omega
      have one : x≠1 := by omega
      split_ifs <;> simp [no,z,one]
  rw [eq]
  split_ifs <;> decide

theorem pad_partition (F : Family) (rev : Bool) (j w r : Nat) :
    inputCells F rev j w r ∪ padCells F rev j w r =
      BandChart.inherited (rotated F rev) j r ∪ overlay F rev j w r := by
  ext x
  simp only [inputCells,padCells,Finset.mem_union,Finset.mem_filter]
  by_cases two : x<2
  · simp only [two,not_le.mpr two,and_true,and_false,or_false]
  · simp only [two,Nat.le_of_not_gt two,and_true,and_false,or_false]
 

theorem row_fits {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) (limit : j+w≤31) :
    LowerBand.FitsRow (encode (BandChart.state (rotatedValid h rev) j w r).now)
      (encode (BandChart.state (rotatedValid h rev) j w r).next)
      (encode (inputCells F rev j w r)) (encode (padCells F rev j w r))
      (pack (BandChart.grp (rotatedValid h rev) j w r)) := by
  obtain ⟨low,high,prior⟩ := BandChart.clears (rotatedValid h rev) j w r limit
  refine ⟨(disjoint_iff_zero ..).mp low,(disjoint_iff_zero ..).mp high,?_⟩
  change ((encode _ ||| encode _) &&& (encode _ ||| encode _))=0
  rw [←encode_or,←encode_or,←disjoint_iff_zero,pad_partition]
  exact Finset.disjoint_union_left.mpr ⟨prior.symm,overlay_disjoint h rev j w r limit⟩

noncomputable def letter {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) : LowerBand.Mark :=
  LowerBand.observe w (encode (BandChart.state (rotatedValid h rev) j w r).now)
    (encode (BandChart.state (rotatedValid h rev) j w r).next)
    (encode (inputCells F rev j w r)) (encode (padCells F rev j w r))
    (pack (BandChart.grp (rotatedValid h rev) j w r))

def stageAt (F : Family) (rev : Bool) (j w r : Nat) : LowerBand.Stage :=
  ⟨if r<15 then tilesAt w else [],encode (padCells F rev j w r)⟩

theorem physical_row {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) (limit : j+w≤31)
    (row : r<17) : LowerBand.Physical w
      (encode (BandChart.state (rotatedValid h rev) j w r).now)
      (encode (BandChart.state (rotatedValid h rev) j w r).next)
      (stageAt F rev j w r) (letter h rev j w r) := by
  exact ⟨_,encode_small _ (input_bound F rev j w r),_,physical_pool h rev j w r row,row_fits h rev j w r limit,rfl⟩

theorem next_row {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w r : Nat) :
    (letter h rev j w r).low=encode (BandChart.state (rotatedValid h rev) j w (r+1)).now ∧
    (letter h rev j w r).high=encode (BandChart.state (rotatedValid h rev) j w (r+1)).next := by
  rw [←BandChart.state_step]
  exact ⟨(encode_or ..).symm,rfl⟩

def stageList (F : Family) (rev : Bool) (j w : Nat) : Nat → Nat → List LowerBand.Stage
  | 0,_ => []
  | n+1,r => stageAt F rev j w r :: stageList F rev j w n (r+1)

noncomputable def marks {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w : Nat) :
    Nat → Nat → List LowerBand.Mark
  | 0,_ => []
  | n+1,r => letter h rev j w r :: marks h rev j w n (r+1)

def follow (t : LowerBand.Table) : List LowerBand.Mark → LowerBand.State → LowerBand.State
  | [],q => q
  | a::as,q => follow t as (LowerBand.move t q a)

theorem physical_rows {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w : Nat) (limit : j+w≤31)
    (t : LowerBand.Table) (n r : Nat) (bound : r+n≤17) (q : LowerBand.State)
    (low : q.low=encode (BandChart.state (rotatedValid h rev) j w r).now)
    (high : q.high=encode (BandChart.state (rotatedValid h rev) j w r).next) :
    LowerBand.RowsRun t w (stageList F rev j w n r) q (follow t (marks h rev j w n r) q) ∧
    (follow t (marks h rev j w n r) q).low=encode (BandChart.state (rotatedValid h rev) j w (r+n)).now ∧
    (follow t (marks h rev j w n r) q).high=encode (BandChart.state (rotatedValid h rev) j w (r+n)).next := by
  induction n generalizing r q with
  | zero => exact ⟨LowerBand.RowsRun.stop _,low,high⟩
  | succ n ih =>
    obtain ⟨nl,nh⟩ := next_row h rev j w r
    have phys : LowerBand.Physical w q.low q.high (stageAt F rev j w r) (letter h rev j w r) := by
      rw [low,high]
      exact physical_row h rev j w r limit (by omega)
    obtain ⟨tail,lo,hi⟩ := ih (r+1) (by omega) (LowerBand.move t q (letter h rev j w r)) nl nh
    rw [show r+1+n=r+(n+1) by omega] at lo hi
    exact ⟨LowerBand.RowsRun.step phys tail,lo,hi⟩

theorem registered_band {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w : Nat)
    (limit : j+w≤31) (t : LowerBand.Table) (src dst : Nat) :
    let q := LowerBand.initial src dst
    let f := follow t (marks h rev j w 17 0) q
    LowerBand.RowsRun t w (stageList F rev j w 17 0) q f ∧ f.low=0 ∧ f.high=0 := by
  dsimp only
  have blank : encode (pending emptyGroup emptyGroup).now=0 ∧
      encode (pending emptyGroup emptyGroup).next=0 := by decide
  have first := start_empty h rev j w
  have last := finish_empty h rev j w
  have lo : (LowerBand.initial src dst).low=encode (BandChart.state (rotatedValid h rev) j w 0).now := by
    rw [first]
    exact blank.1.symm
  have hi : (LowerBand.initial src dst).high=encode (BandChart.state (rotatedValid h rev) j w 0).next := by
    rw [first]
    exact blank.2.symm
  obtain ⟨run,low,high⟩ := physical_rows h rev j w limit t 17 0 (by decide) (LowerBand.initial src dst) lo hi
  change _=encode (BandChart.state (rotatedValid h rev) j w 17).now at low
  change _=encode (BandChart.state (rotatedValid h rev) j w 17).next at high
  rw [last,blank.1] at low
  rw [last,blank.2] at high
  exact ⟨run,low,high⟩

end CapDP.LowerBandChart
