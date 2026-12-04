import UpperChart

/-! Exact endpoints of the western and reflected eastern halves of the upper cap. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (absCol absAnchor absArm width world chart mem_chart)
open CapDP.WeightedSeam

theorem group_stops {F : Family} (valid : IsPacking 33 F) (rev : Bool) {c : Nat}
    (beyond : width rev ≤ c) (d : Nat) (hd : d<3) (r : Nat) :
    r ∉ lane (grp valid rev c) d := by
  intro hit
  have hs := (mem_stamp_lane c _ r d hd).mpr hit
  rw [actualGroup_stamp] at hs
  obtain ⟨g,legal,hF,_⟩ := (mem_poolCover ..).mp hs
  obtain ⟨i,_,a,b,rfl⟩ := legal_origin legal
  rw [stamp_tile] at hF
  obtain ⟨t,chosen,eq⟩ := (mem_chart ..).mp hF
  have id := anchor_orient_injective (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega) (bit_le a) (bit_le b) eq
  have bound := chosen.2.1
  omega

noncomputable abbrev finish {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  state valid rev (width rev)

theorem upper_by_lag {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat) :
    (r,c)∈upperCovered (family F rev) 16 ↔ r∈(lag valid rev c 2).last ∨
      r∈(lag valid rev c 1).middle ∨ r∈(grp valid rev c).first := by
  have h := upper_ages (validSide valid rev) 16 c r
  change _ ↔ _ ∨ _ ∨ r∈(lag valid rev c 0).first at h
  rwa [lag_zero] at h

theorem endpoint_first {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (finish valid rev).now ↔ (r,width rev) ∈ upperCovered (family F rev) 16 := by
  have h := upper_by_lag valid rev r (width rev)
  have no := group_stops valid rev (le_refl _) 0 (by decide) r
  change r ∉ (grp valid rev (width rev)).first at no
  change r ∈ (lag valid rev (width rev) 2).last ∪ (lag valid rev (width rev) 1).middle ↔ _
  rw [Finset.mem_union]
  tauto

theorem endpoint_second {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (finish valid rev).next ↔ (r,width rev+1) ∈ upperCovered (family F rev) 16 := by
  have h := upper_by_lag valid rev r (width rev+1)
  rw [lag_succ_two,lag_succ_one] at h
  have z := group_stops valid rev (show width rev≤width rev+1 by omega) 0 (by decide) r
  have m := group_stops valid rev (le_refl _) 1 (by decide) r
  change r∉(grp valid rev (width rev+1)).first at z
  change r∉(grp valid rev (width rev)).middle at m
  change r∈(lag valid rev (width rev) 1).last ↔ _
  tauto

theorem core_cover {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat) (hr : r<16) :
    (r,c)∈upperCovered (family F rev) 16 ↔ (r,c)∈covered (family F rev) :=
  (upper_ages (validSide valid rev) 16 c r).trans (core_ages (validSide valid rev) 16 c r hr).symm

theorem opposite_disjoint {F : Family} (valid : IsPacking 33 F) {r c : Nat}
    (hc : c < 33) (left : (r,c) ∈ covered (family F false))
    (right : (r,32-c) ∈ covered (family F true)) : False := by
  obtain ⟨s,hs,ps⟩ := Finset.mem_biUnion.mp left
  obtain ⟨t,ht,pt⟩ := Finset.mem_biUnion.mp right
  obtain ⟨l,hl,rfl⟩ := (mem_chart ..).mp hs
  obtain ⟨u,hu,rfl⟩ := (mem_chart ..).mp ht
  have le := CapDP.LowerPhysical.shape_image 0 false l.1.val l.2.1.val l.2.2.1.val l.2.2.2.val
    (by omega) (by omega) (by omega)
  have re := CapDP.LowerPhysical.shape_image 0 true u.1.val u.2.1.val u.2.2.1.val u.2.2.2.val
    (by omega) (by omega) (by omega)
  have ne : (slotShape l).image (world 0 false) ≠ (slotShape u).image (world 0 true) := by
    intro eq
    unfold slotShape at eq
    rw [le,re] at eq
    have jl : l.2.1.val < 16 := hl.2.1
    have jr : u.2.1.val < 15 := hu.2.1
    have cols := (anchor_orient_injective (by omega) (by change l.2.2.2.val≤1; omega)
      (by omega) (by change 1-u.2.2.2.val≤1; omega) eq).2.1
    change l.2.1.val=30-u.2.1.val at cols
    omega
  have lp : (0+r,c) ∈ (slotShape l).image (world 0 false) := Finset.mem_image.mpr ⟨_,ps,rfl⟩
  have rp : (0+r,c) ∈ (slotShape u).image (world 0 true) := by
    refine Finset.mem_image.mpr ⟨_,pt,?_⟩
    change (0+r,32-(32-c))=(0+r,c)
    rw [show 32-(32-c)=c by omega]
  exact Finset.disjoint_left.mp (valid.2 hl.2.2 hu.2.2 ne) lp rp

theorem physical_clear {F : Family} (valid : IsPacking 33 F) :
    Disjoint (finish valid false).now (finish valid true).next ∧
      Disjoint (finish valid false).next (finish valid true).now := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro r west east
    exact opposite_disjoint valid (c:=16) (by decide)
      (CapDP.LowerPhysical.upper_subset _ _ ((endpoint_first ..).mp west))
      (CapDP.LowerPhysical.upper_subset _ _ ((endpoint_second ..).mp east))
  · apply Finset.disjoint_left.mpr
    intro r west east
    exact opposite_disjoint valid (c:=17) (by decide)
      (CapDP.LowerPhysical.upper_subset _ _ ((endpoint_second ..).mp west))
      (CapDP.LowerPhysical.upper_subset _ _ ((endpoint_first ..).mp east))

theorem seam_rows {F : Family} (valid : IsPacking 33 F) :
    Finset.range 16 \ ((finish valid false).now∪(finish valid true).next) = localHoles F false 16 ∧
    Finset.range 16 \ ((finish valid false).next∪(finish valid true).now) = localHoles F false 17 := by
  constructor
  · ext r
    by_cases hr : r<16
    · have on : (r,16)∈board 33 := mem_board.mpr ⟨by omega,by decide⟩
      have joint := split_covered valid r 16 (by decide)
      have w := (endpoint_first valid false r).trans (core_cover valid false r _ hr)
      have e := (endpoint_second valid true r).trans (core_cover valid true r _ hr)
      change r∈(finish valid false).now ↔ (r,16)∈covered (family F false) at w
      change r∈(finish valid true).next ↔ (r,16)∈covered (family F true) at e
      change _ ↔ (r,16)∈covered (family F false) ∨ (r,16)∈covered (family F true) at joint
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,localHoles,
        Finset.mem_filter,holes,absCol,Bool.false_eq_true,↓reduceIte,on]
      tauto
    · simp [localHoles,hr]
  · ext r
    by_cases hr : r<16
    · have on : (r,17)∈board 33 := mem_board.mpr ⟨by omega,by decide⟩
      have joint := split_covered valid r 17 (by decide)
      have w := (endpoint_second valid false r).trans (core_cover valid false r _ hr)
      have e := (endpoint_first valid true r).trans (core_cover valid true r _ hr)
      change r∈(finish valid false).next ↔ (r,17)∈covered (family F false) at w
      change r∈(finish valid true).now ↔ (r,15)∈covered (family F true) at e
      change _ ↔ (r,17)∈covered (family F false) ∨ (r,15)∈covered (family F true) at joint
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,localHoles,
        Finset.mem_filter,holes,absCol,Bool.false_eq_true,↓reduceIte,on]
      tauto
    · simp [localHoles,hr]

theorem seam_card {F : Family} (valid : IsPacking 33 F) :
    vacancies 16 (finish valid false) (finish valid true) =
      (localHoles F false 16).card+(localHoles F false 17).card := by
  rw [vacancies,(seam_rows valid).1,(seam_rows valid).2]

end CapDP.UpperChart
