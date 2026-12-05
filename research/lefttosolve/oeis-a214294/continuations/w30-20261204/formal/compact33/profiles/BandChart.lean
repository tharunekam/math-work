import UpperBandCore
import PhysicalStack

set_option maxHeartbeats 150000


/-! Physical geometry of a full-width extension below a specified inherited interface. -/
namespace CapDP.BandChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (chart chart_packing absCol absAnchor absArm world)
open CapDP.UpperChart (bandCover band_witness upper_witness)
open CapDP.PhysicalImage CapDP.SymbolicImage

abbrev normalized (F : Family) (lo : Nat) := chart F lo 31 false

theorem band_chart {F : Family} (valid : IsPacking 33 F) (lo h r c : Nat) (inside : lo+h≤31) :
    (r,c)∈upperCovered (normalized F lo) h ↔ (lo+r,c)∈bandCover F lo (lo+h) := by
  constructor
  · intro hit
    obtain ⟨i,j,a,b,hi,hj,ha,hb,chosen,cell⟩ := (upper_witness (normalized F lo) h (r,c)).mp hit
    have original := CapDP.LowerPhysical.chart_tile_image chosen
    have eq := CapDP.LowerPhysical.shape_image lo false i j a b (by omega) ha hb
    have worldPt : world lo false (r,c)∈(vCells i j a b).image (world lo false) :=
      Finset.mem_image.mpr ⟨_,cell,rfl⟩
    rw [eq] at original worldPt
    have low : lo ≤ lo+i := Nat.le_add_right lo i
    have high : lo+i < lo+h := Nat.add_lt_add_left hi lo
    exact (band_witness valid lo (lo+h) (lo+r,c)).mpr
      ⟨lo+i,j,a,b,low,high,hj,ha,hb,original,worldPt⟩
  · intro hit
    obtain ⟨i,j,a,b,low,up,hj,ha,hb,chosen,cell⟩ := (band_witness valid lo (lo+h) (lo+r,c)).mp hit
    change lo ≤ i at low
    change i < lo+h at up
    change j < 31 at hj
    have undo : lo+(i-lo)=i := by omega
    have rowLegal : lo+(i-lo)<31 := by rw [undo]; omega
    have chosen' : vCells (i-lo) j a b∈normalized F lo := by
      apply CapDP.LowerPhysical.chart_tile (k:=lo) (w:=31) (i:=i-lo) (j:=j) (a:=a) (b:=b) (rev:=false) rowLegal hj hj ha hb
      simpa only [undo,absAnchor,absArm,Bool.false_eq_true,↓reduceIte] using chosen
    apply (upper_witness (normalized F lo) h (r,c)).mpr
    refine ⟨i-lo,j,a,b,by omega,hj,ha,hb,chosen',?_⟩
    have bounds := (mem_shape ha hb).mp cell
    apply (mem_shape ha hb).mpr
    omega

abbrev chartValid {F : Family} (valid : IsPacking 33 F) (lo : Nat) := chart_packing valid lo 31 false

noncomputable abbrev grp {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) :=
  actualGroup (chartValid valid lo) h c

noncomputable abbrev lag {F : Family} (valid : IsPacking 33 F) (lo h c n : Nat) :=
  aged (chartValid valid lo) h c n

noncomputable def state {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) : Boundary :=
  pending (lag valid lo h c 2) (lag valid lo h c 1)

def inherited (F : Family) (lo c : Nat) : Rows :=
  (Finset.range 2).filter (fun r => lo+r∈actualMask F lo c)

theorem mem_inherited (F : Family) (lo r c : Nat) : r∈inherited F lo c ↔ lo+r∈actualMask F lo c := by
  constructor
  · intro x
    exact (Finset.mem_filter.mp x).2
  · intro x
    have bound := overhang_bound ((mem_actualMask ..).mp x).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),x⟩

def full (s : Boundary) (g : CapDP.GeometryTransfer.Group) (p : Rows) := s.now∪g.first∪p

theorem active_band {F : Family} (valid : IsPacking 33 F) (lo h r c : Nat) (inside : lo+h≤31) :
    r∈(state valid lo h c).now∪(grp valid lo h c).first ↔ (lo+r,c)∈bandCover F lo (lo+h) := by
  have hband := upper_ages (chartValid valid lo) h c r
  have now : lag valid lo h c 0=grp valid lo h c := by simp [lag,grp,aged]
  change _ ↔ r∈(lag valid lo h c 2).last ∨ r∈(lag valid lo h c 1).middle ∨
    r∈(lag valid lo h c 0).first at hband
  rw [now] at hband
  rw [←band_chart valid lo h r c inside,hband]
  simp only [state,pending,Finset.mem_union]
  tauto

theorem exact_full {F : Family} (valid : IsPacking 33 F) (lo h r c : Nat) (inside : lo+h≤31) :
    r∈full (state valid lo h c) (grp valid lo h c) (inherited F lo c) ↔
      (lo+r,c)∈upperCovered F (lo+h) := by
  have recent := active_band valid lo h r c inside
  have prior := mem_inherited F lo r c
  have oldMask := mem_actualMask F lo c (lo+r)
  have mono : upperCovered F lo ⊆ upperCovered F (lo+h) :=
    CapDP.UpperChart.upper_mono F (by omega)
  change r∈((state valid lo h c).now∪(grp valid lo h c).first)∪inherited F lo c ↔ _
  constructor
  · intro hit
    rcases Finset.mem_union.mp hit with newHit | oldHit
    · exact (Finset.mem_sdiff.mp (recent.mp newHit)).1
    · exact mono (oldMask.mp (prior.mp oldHit)).1
  · intro hit
    by_cases oldHit : (lo+r,c)∈upperCovered F lo
    · exact Finset.mem_union.mpr (Or.inr (prior.mpr (oldMask.mpr ⟨oldHit,by omega⟩)))
    · exact Finset.mem_union.mpr (Or.inl (recent.mpr (Finset.mem_sdiff.mpr ⟨hit,oldHit⟩)))

theorem clears {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) (inside : lo+h≤31) :
    Disjoint (state valid lo h c).now (grp valid lo h c).first ∧
    Disjoint (state valid lo h c).next (grp valid lo h c).middle ∧
    Disjoint ((state valid lo h c).now∪(grp valid lo h c).first) (inherited F lo c) := by
  have fit := (fits_pending ..).mpr (actual_fit (chartValid valid lo) h c)
  refine ⟨fit.1,fit.2.1,Finset.disjoint_left.mpr ?_⟩
  intro r tile pre
  have fresh := (active_band valid lo h r c inside).mp tile
  have old := ((mem_actualMask ..).mp ((mem_inherited ..).mp pre)).1
  exact (Finset.mem_sdiff.mp fresh).2 old

theorem state_step {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) :
    advance (state valid lo h c) (grp valid lo h c)=state valid lo h (c+1) := by
  have two : lag valid lo h (c+1) 2=lag valid lo h c 1 := by
    by_cases pos : 1≤c
    · simp only [lag,aged,if_pos pos,if_pos (show 2≤c+1 by omega),show c+1-2=c-1 by omega]
    · simp only [lag,aged,if_neg pos,if_neg (show ¬2≤c+1 by omega)]
  have one : lag valid lo h (c+1) 1=grp valid lo h c := by simp [lag,grp,aged]
  rw [state,state,one,two,advance_pending]

def layerRows (F : Family) (lo h c : Nat) : Rows :=
  (Finset.range h).filter (fun r => (lo+r,c)∈holes 33 F)

theorem exact_holes {F : Family} (valid : IsPacking 33 F) (lo h c : Nat)
    (inside : lo+h≤31) (hc : c<33) :
    Finset.range h \ full (state valid lo h c) (grp valid lo h c) (inherited F lo c) =
      layerRows F lo h c := by
  ext r
  by_cases row : r<h
  · have on : (lo+r,c)∈board 33 := mem_board.mpr ⟨by omega,hc⟩
    have within : lo+r<lo+h := by omega
    have allCover := (upper_ages valid (lo+h) c (lo+r)).trans (core_ages valid (lo+h) c (lo+r) within).symm
    simp only [Finset.mem_sdiff,Finset.mem_range,layerRows,Finset.mem_filter,row,true_and,holes,on,
      exact_full valid lo h r c inside,allCover]
  · simp [layerRows,row]

def inputDigit (F : Family) (lo c : Nat) : PairDigit :=
  pairBits (decide (lo∈actualMask F lo c)) (decide (lo+1∈actualMask F lo c))

def outputDigit (h : Nat) (filled : Rows) : PairDigit :=
  pairBits (decide (h∈filled)) (decide (h+1∈filled))

theorem exact_spill {F : Family} (valid : IsPacking 33 F) (lo h c : Nat) (inside : lo+h≤31) :
    outputDigit h (full (state valid lo h c) (grp valid lo h c) (inherited F lo c)) =
      inputDigit F (lo+h) c := by
  unfold outputDigit inputDigit
  have bit (r : Nat) (above : h ≤ r) :
      (r∈full (state valid lo h c) (grp valid lo h c) (inherited F lo c)) ↔
      lo+r∈actualMask F (lo+h) c := by
    rw [exact_full valid lo h r c inside,mem_actualMask,and_iff_left (show lo+h≤lo+r by omega)]
  have a : decide (h∈full (state valid lo h c) (grp valid lo h c) (inherited F lo c)) =
      decide (lo+h∈actualMask F (lo+h) c) := by
    by_cases pos : h∈full (state valid lo h c) (grp valid lo h c) (inherited F lo c)
    · simp [pos, (bit h (Nat.le_refl h)).mp pos]
    · have neg : lo+h∉actualMask F (lo+h) c := fun hit => pos ((bit h (Nat.le_refl h)).mpr hit)
      simp [pos,neg]
  have eq : lo+(h+1)=lo+h+1 := by omega
  have second := bit (h+1) (by omega)
  rw [eq] at second
  have b : decide (h+1∈full (state valid lo h c) (grp valid lo h c) (inherited F lo c)) =
      decide (lo+h+1∈actualMask F (lo+h) c) := by
    by_cases pos : h+1∈full (state valid lo h c) (grp valid lo h c) (inherited F lo c)
    · simp [pos,second.mp pos]
    · have neg : lo+h+1∉actualMask F (lo+h) c := fun hit => pos (second.mpr hit)
      simp [pos,neg]
  rw [a,b]

end CapDP.BandChart
