import LowerPhysical
import LowerBits

/-! A registered residual family takes genuine edges of both minimum-cost
half transfers, with the physical hole ledger in every finalized column. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerTransfer
open CapDP.LowerBits (physicalEdges)

def width (rev : Bool) : Nat := if rev then 15 else 16
abbrev normalized (F : Family) (rev : Bool) := chart F 16 (width rev) rev
abbrev normalizedValid {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  chart_packing valid 16 (width rev) rev

def pre (F : Family) (rev : Bool) (c : Nat) : Finset Nat :=
  (Finset.range 17).filter fun r => 16+r ∈ actualMask F 16 (absCol rev c)

def holeRows (F : Family) (rev : Bool) (c : Nat) : Finset Nat :=
  (Finset.range 17).filter fun r => world 16 rev (r,c) ∈ holes 33 F

theorem normalized_columns {F : Family} {rev : Bool} {r c : Nat}
    (h : (r,c) ∈ covered (normalized F rev)) : c < width rev + 2 := by
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hw := chosen.2.1
  have bd := (mem_shape (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega)).mp hp
  omega

theorem normalized_coverage (F : Family) (rev : Bool) :
    upperCovered (normalized F rev) 15 = covered (normalized F rev) := by
  apply Finset.Subset.antisymm (upper_subset _ _)
  intro p hp
  obtain ⟨s,hs,hit⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hr := chosen.1
  exact shape_in_upper (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val) (b:=t.2.2.2.val)
    (by omega) (by omega) (by omega) (by omega) hs hit

theorem physical_column {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat)
    (hc : c < width rev) : world 16 rev (r,c) ∈ covered F ↔
      16+r ∈ actualMask F 16 (absCol rev c) ∨ (r,c) ∈ covered (normalized F rev) := by
  cases rev
  · have cut := registered_split valid 16 r c (by simpa [width] using lt_trans hc (by decide : 16 < 33))
    have no : (r,32-c) ∉ covered (normalized F true) := by
      intro h
      have lim := normalized_columns h
      simp [width] at lim hc
      omega
    change (r,32-c) ∉ covered (chart F 16 15 true) at no
    exact cut.trans (or_congr Iff.rfl (or_iff_left no))
  · have cc : c < 15 := hc
    have undo : 32-(32-c)=c := by omega
    have cut := registered_split valid 16 r (32-c) (by omega)
    have no : (r,32-c) ∉ covered (normalized F false) := by
      intro h
      have lim := normalized_columns h
      simp [width] at lim
      omega
    rw [undo] at cut
    change (r,32-c) ∉ covered (chart F 16 16 false) at no
    exact cut.trans (or_congr Iff.rfl (or_iff_right no))

noncomputable abbrev grp {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :=
  actualGroup (normalizedValid valid rev) 15 c

noncomputable abbrev lag {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c n : Nat) :=
  aged (normalizedValid valid rev) 15 c n

noncomputable def state {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) : Seam :=
  ⟨pre F rev c ∪ ((lag valid rev c 2).last ∪ (lag valid rev c 1).middle),
   pre F rev (c+1) ∪ (lag valid rev c 1).last⟩

theorem lag_zero {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev c 0 = grp valid rev c := by simp [lag,grp,aged]

theorem lag_succ_one {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev (c+1) 1 = grp valid rev c := by simp [lag,grp,aged]

theorem lag_succ_two {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev (c+1) 2 = lag valid rev c 1 := by
  by_cases h : 1 ≤ c
  · simp only [lag,aged,if_pos h,if_pos (show 2 ≤ c+1 by omega),show c+1-2=c-1 by omega]
  · simp only [lag,aged,if_neg h,if_neg (show ¬2 ≤ c+1 by omega)]

theorem grp_in {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) : grp valid rev c ∈ groups (tilesAt 15) := by
  have hw : width rev ≤ 16 := by cases rev <;> decide
  have pick := selected_mem (chosen_selection (normalizedValid valid rev) 15 c)
  simpa only [grp,actualGroup,columnTiles,if_pos (show c+3 ≤ 33 by omega)] using pick

theorem group_avoids_pre {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c d : Nat)
    (hd : d < 3) : Disjoint (pre F rev (c+d)) (lane (grp valid rev c) d) := by
  apply Finset.disjoint_left.mpr
  intro r fixed used
  have hp := (mem_stamp_lane c _ r d hd).mpr used
  rw [actualGroup_stamp] at hp
  obtain ⟨tile,_,chosen,point⟩ := (mem_poolCover ..).mp hp
  have hit : (r,c+d) ∈ covered (normalized F rev) := Finset.mem_biUnion.mpr ⟨_,chosen,point⟩
  exact actual_chart_disjoint valid hit ((mem_actualMask ..).mp (Finset.mem_filter.mp fixed).2).1

theorem registered_allowed {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    LowerBits.allowed (state valid rev c) (pre F rev (c+2)) (grp valid rev c) := by
  have p₀ := group_avoids_pre valid rev c 0 (by decide)
  have p₁ := group_avoids_pre valid rev c 1 (by decide)
  have p₂ := group_avoids_pre valid rev c 2 (by decide)
  change Disjoint (pre F rev c) (grp valid rev c).first at p₀
  change Disjoint (pre F rev (c+1)) (grp valid rev c).middle at p₁
  change Disjoint (pre F rev (c+2)) (grp valid rev c).last at p₂
  have a := actual_fit (normalizedValid valid rev) 15 c
  obtain ⟨d₂,d₁,d₀,_⟩ := a
  refine ⟨?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro r hr hg
    rcases Finset.mem_union.mp hr with fixed | prior
    · exact Finset.disjoint_left.mp p₀ fixed hg
    · rcases Finset.mem_union.mp prior with old | last
      · exact Finset.disjoint_left.mp d₂ old hg
      · exact Finset.disjoint_left.mp d₁ last hg
  · apply Finset.disjoint_left.mpr
    intro r hr hg
    rcases Finset.mem_union.mp hr with fixed | prior
    · exact Finset.disjoint_left.mp p₁ fixed hg
    · exact Finset.disjoint_left.mp d₀ prior hg
  · exact p₂

theorem registered_next {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    LowerBits.newState (state valid rev c) (pre F rev (c+2)) (grp valid rev c) =
      state valid rev (c+1) := by
  simp [LowerBits.newState,state,lag_succ_one,lag_succ_two,Finset.union_assoc]

theorem registered_charge_rows {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) :
    Finset.range 17 \ ((state valid rev c).first ∪ (grp valid rev c).first) = holeRows F rev c := by
  ext r
  by_cases row : r < 17
  · have hw : width rev ≤ 16 := by cases rev <;> decide
    have ac : absCol rev c < 33 := by cases rev <;> simp [absCol] <;> omega
    have here : world 16 rev (r,c) ∈ board 33 := mem_board.mpr ⟨by change 16+r<33; omega,ac⟩
    have cov := physical_column valid rev r c hc
    have ages := upper_ages (normalizedValid valid rev) 15 c r
    rw [normalized_coverage] at ages
    change (r,c) ∈ covered (normalized F rev) ↔ r ∈ (lag valid rev c 2).last ∨
      r ∈ (lag valid rev c 1).middle ∨ r ∈ (lag valid rev c 0).first at ages
    rw [lag_zero] at ages
    have fixed : r ∈ pre F rev c ↔ 16+r ∈ actualMask F 16 (absCol rev c) := by
      simp only [pre,Finset.mem_filter,Finset.mem_range,row,true_and]
    have filled : r ∈ (state valid rev c).first ∪ (grp valid rev c).first ↔
        world 16 rev (r,c) ∈ covered F := by
      change r ∈ ((pre F rev c ∪ ((lag valid rev c 2).last ∪ (lag valid rev c 1).middle)) ∪
        (grp valid rev c).first) ↔ _
      simp only [Finset.mem_union,or_assoc]
      exact (or_congr fixed ages.symm).trans cov.symm
    simp only [Finset.mem_sdiff,Finset.mem_range,holeRows,Finset.mem_filter,holes,
      row,here,true_and,filled]
  · simp [holeRows,row]

theorem registered_edge {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) :
    (state valid rev (c+1),(holeRows F rev c).card) ∈
      physicalEdges (tilesAt 15) (pre F rev (c+2)) (state valid rev c) := by
  apply Finset.mem_image.mpr
  exact ⟨_,Finset.mem_filter.mpr ⟨grp_in valid rev c hc,registered_allowed valid rev c⟩,
    Prod.ext (registered_next valid rev c) (congrArg Finset.card (registered_charge_rows valid rev c hc))⟩

def steps (F : Family) (rev : Bool) : Nat → Nat → List (Seam → Layer Seam)
  | 0,_ => []
  | n+1,c => physicalEdges (tilesAt 15) (pre F rev (c+2)) :: steps F rev n (c+1)

def coreCost (F : Family) (rev : Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,c => (holeRows F rev c).card + coreCost F rev n (c+1)

theorem follow {F : Family} (valid : IsPacking 33 F) (rev : Bool) (n c : Nat)
    (bound : c+n ≤ width rev) (start : Layer Seam) (paid : Nat)
    (hstart : (state valid rev c,paid) ∈ start) :
    (state valid rev (c+n),paid+coreCost F rev n c) ∈
      run false (steps F rev n c) start := by
  induction n generalizing c start paid with
  | zero => simpa [run,steps,coreCost] using hstart
  | succ n ih =>
    have edge := registered_edge valid rev c (by omega)
    have next : (state valid rev (c+1),paid+(holeRows F rev c).card) ∈
        extend start (physicalEdges (tilesAt 15) (pre F rev (c+2))) :=
      Finset.mem_biUnion.mpr ⟨_,hstart,Finset.mem_image.mpr ⟨_,edge,rfl⟩⟩
    have finish := ih (c+1) (by omega) _ _ next
    simpa only [steps,run,Bool.false_eq_true,↓reduceIte,coreCost,Nat.add_assoc,
      show c+1+n=c+(n+1) by omega] using finish

def seed (F : Family) (rev : Bool) : Layer Seam := {(⟨pre F rev 0,pre F rev 1⟩,0)}

theorem registered_half {F : Family} (valid : IsPacking 33 F) (rev : Bool) :
    (state valid rev (width rev),coreCost F rev (width rev) 0) ∈
      run false (steps F rev (width rev) 0) (seed F rev) := by
  have initial : (state valid rev 0,0) ∈ seed F rev := by simp [state,seed,lag,aged,emptyGroup]
  simpa using follow valid rev (width rev) 0 (by omega) (seed F rev) 0 initial

end CapDP.LowerPhysical
