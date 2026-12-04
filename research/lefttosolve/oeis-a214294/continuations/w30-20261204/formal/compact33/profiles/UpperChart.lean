import PhysicalStack
import LowerStack

set_option maxHeartbeats 150000


/-! Split the original placement anchors into the two physical upper half-column schedules. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (absCol absAnchor absArm world width chart chart_packing mem_chart)
open CapDP.SymbolicImage CapDP.PhysicalImage CapDP.WeightedPhysical

abbrev family (F : Family) (rev : Bool) := chart F 0 (width rev) rev
abbrev validSide {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  chart_packing valid 0 (width rev) rev

noncomputable abbrev grp {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :=
  actualGroup (validSide valid rev) 16 c

noncomputable abbrev lag {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c n : Nat) :=
  aged (validSide valid rev) 16 c n

noncomputable def state {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) : Boundary :=
  pending (lag valid rev c 2) (lag valid rev c 1)

def localHoles (F : Family) (rev : Bool) (c : Nat) : Rows :=
  (Finset.range 16).filter fun r => (r,absCol rev c) ∈ holes 33 F

def costFrom (F : Family) (rev : Bool) : Nat → Nat → Nat :=
  CapDP.LowerPhysical.countFrom (fun c => (localHoles F false c).card) rev

theorem cost_succ (F : Family) (rev : Bool) (n c : Nat) :
    costFrom F rev (n+1) c=(localHoles F rev c).card+costFrom F rev n (c+1) := rfl

theorem emptyMask (F : Family) (r c : Nat) : r∉actualMask F 0 c := by
  intro hit
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ((mem_actualMask ..).mp hit).1
  obtain ⟨g,hg,_,_⟩ := (mem_poolCover ..).mp hj
  obtain ⟨row,impossible,_,_,_⟩ := legal_origin hg
  omega

theorem split_covered {F : Family} (valid : IsPacking 33 F) (r c : Nat) (hc : c<33) :
    (r,c)∈covered F ↔ (r,c)∈covered (family F false) ∨ (r,32-c)∈covered (family F true) := by
  change (r,c)∈covered F ↔ (r,c)∈covered (chart F 0 16 false) ∨
    (r,32-c)∈covered (chart F 0 15 true)
  have st := CapDP.LowerPhysical.registered_split valid 0 r c hc
  rw [Nat.zero_add r] at st
  exact st.trans (or_iff_right (emptyMask F r c))

theorem bound_column {F : Family} {rev : Bool} {r c : Nat}
    (h : (r,c)∈covered (family F rev)) : c<width rev+2 := by
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hw := chosen.2.1
  have bd := (mem_shape (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega)).mp hp
  omega

theorem physical_column {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat)
    (hc : c<width rev) : (r,absCol rev c)∈covered F ↔ (r,c)∈covered (family F rev) := by
  cases rev
  · have cc : c<16 := hc
    have rel := split_covered valid r c (by omega)
    have no : (r,32-c)∉covered (family F true) := by
      intro h
      have lim := bound_column h
      change 32-c<15+2 at lim
      omega
    simpa only [absCol,Bool.false_eq_true,↓reduceIte,no,or_false] using rel
  · have cc : c<15 := hc
    have undo : 32-(32-c)=c := by omega
    have rel := split_covered valid r (32-c) (by omega)
    have no : (r,32-c)∉covered (family F false) := by
      intro h
      have lim := bound_column h
      change 32-c<16+2 at lim
      omega
    simpa only [absCol,↓reduceIte,no,false_or,undo] using rel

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
    (hc : c<width rev) : grp valid rev c ∈ groups (tilesAt 16) := by
  have hw : width rev ≤ 16 := by cases rev <;> decide
  have pick := selected_mem (chosen_selection (validSide valid rev) 16 c)
  simpa only [grp,actualGroup,columnTiles,if_pos (show c+3 ≤ 33 by omega)] using pick

theorem step_state {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    advance (state valid rev c) (grp valid rev c)=state valid rev (c+1) := by
  unfold state
  rw [lag_succ_one,lag_succ_two,advance_pending]

theorem start_state {F : Family} (valid : IsPacking 33 F) (rev : Bool) :
    state valid rev 0=pending emptyGroup emptyGroup := by simp [state,lag,aged]

theorem group_clear {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    Disjoint (state valid rev c).now (grp valid rev c).first ∧
    Disjoint (state valid rev c).next (grp valid rev c).middle := by
  have fit := (fits_pending ..).mpr (actual_fit (validSide valid rev) 16 c)
  exact ⟨fit.1,fit.2.1⟩

theorem registered_charge {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c<width rev) :
    Finset.range 16 \ ((state valid rev c).now ∪ (grp valid rev c).first) = localHoles F rev c := by
  ext r
  by_cases small : r<16
  · have hw : width rev ≤ 16 := by cases rev <;> decide
    have colBound : absCol rev c<33 := by cases rev <;> simp [absCol] <;> omega
    have on : (r,absCol rev c)∈board 33 := mem_board.mpr ⟨by omega,colBound⟩
    have ages := core_ages (validSide valid rev) 16 c r small
    change _ ↔ r∈(lag valid rev c 2).last ∨ r∈(lag valid rev c 1).middle ∨
      r∈(lag valid rev c 0).first at ages
    rw [lag_zero] at ages
    have physical := physical_column valid rev r c hc
    simp only [Finset.mem_sdiff,Finset.mem_range,small,true_and,Finset.mem_union,state,pending,
      localHoles,Finset.mem_filter,holes,on] at *
    tauto
  · simp [localHoles,small]

end CapDP.UpperChart
