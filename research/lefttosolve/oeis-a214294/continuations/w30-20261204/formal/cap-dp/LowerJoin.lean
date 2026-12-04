import LowerSchedule

/-! The two registered residual endpoints meet in absolute columns 16,17.
Both descriptions of the seam contain precisely the same inherited cells. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerTransfer

theorem group_stops {F : Family} (valid : IsPacking 33 F) (rev : Bool) {c : Nat}
    (beyond : width rev ≤ c) (d : Nat) (hd : d < 3) (r : Nat) :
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

theorem covered_by_ages {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat) :
    (r,c) ∈ covered (normalized F rev) ↔ r ∈ (lag valid rev c 2).last ∨
      r ∈ (lag valid rev c 1).middle ∨ r ∈ (grp valid rev c).first := by
  have h := upper_ages (normalizedValid valid rev) 15 c r
  rw [normalized_coverage] at h
  change _ ↔ _ ∨ _ ∨ r ∈ (lag valid rev c 0).first at h
  rwa [lag_zero] at h

noncomputable abbrev endpoint {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  state valid rev (width rev)

theorem endpoint_first {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (endpoint valid rev).first ↔ r ∈ pre F rev (width rev) ∨
      (r,width rev) ∈ covered (normalized F rev) := by
  have h := covered_by_ages valid rev r (width rev)
  have no := group_stops valid rev (le_refl _) 0 (by decide) r
  change r ∉ (grp valid rev (width rev)).first at no
  simp only [endpoint,state,Finset.mem_union]
  tauto

theorem endpoint_second {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (endpoint valid rev).second ↔ r ∈ pre F rev (width rev+1) ∨
      (r,width rev+1) ∈ covered (normalized F rev) := by
  have h := covered_by_ages valid rev r (width rev+1)
  rw [lag_succ_two,lag_succ_one] at h
  have z := group_stops valid rev (show width rev ≤ width rev+1 by omega) 0 (by decide) r
  have m := group_stops valid rev (le_refl _) 1 (by decide) r
  change r ∉ (grp valid rev (width rev+1)).first at z
  change r ∉ (grp valid rev (width rev)).middle at m
  simp only [endpoint,state,Finset.mem_union]
  tauto

theorem opposite_disjoint {F : Family} (valid : IsPacking 33 F) {r c : Nat}
    (hc : c < 33) (left : (r,c) ∈ covered (normalized F false))
    (right : (r,32-c) ∈ covered (normalized F true)) : False := by
  obtain ⟨s,hs,ps⟩ := Finset.mem_biUnion.mp left
  obtain ⟨t,ht,pt⟩ := Finset.mem_biUnion.mp right
  obtain ⟨l,hl,rfl⟩ := (mem_chart ..).mp hs
  obtain ⟨u,hu,rfl⟩ := (mem_chart ..).mp ht
  have le := shape_image 16 false l.1.val l.2.1.val l.2.2.1.val l.2.2.2.val
    (by omega) (by omega) (by omega)
  have re := shape_image 16 true u.1.val u.2.1.val u.2.2.1.val u.2.2.2.val
    (by omega) (by omega) (by omega)
  have ne : (slotShape l).image (world 16 false) ≠ (slotShape u).image (world 16 true) := by
    intro eq
    unfold slotShape at eq
    rw [le,re] at eq
    have jl : l.2.1.val < 16 := hl.2.1
    have jr : u.2.1.val < 15 := hu.2.1
    have cols := (anchor_orient_injective (by omega) (by change l.2.2.2.val≤1; omega)
      (by omega) (by change 1-u.2.2.2.val≤1; omega) eq).2.1
    change l.2.1.val=30-u.2.1.val at cols
    omega
  have lp : (16+r,c) ∈ (slotShape l).image (world 16 false) := Finset.mem_image.mpr ⟨_,ps,rfl⟩
  have rp : (16+r,c) ∈ (slotShape u).image (world 16 true) := by
    refine Finset.mem_image.mpr ⟨_,pt,?_⟩
    change (16+r,32-(32-c))=(16+r,c)
    rw [show 32-(32-c)=c by omega]
  exact Finset.disjoint_left.mp (valid.2 hl.2.2 hu.2.2 ne) lp rp

def base (F : Family) : Seam := ⟨pre F false 16,pre F false 17⟩

theorem pre_at (F : Family) (rev : Bool) (r c : Nat) : r ∈ pre F rev c ↔
    r < 17 ∧ 16+r ∈ actualMask F 16 (absCol rev c) := by simp [pre]

theorem right_pre16 (F : Family) : pre F true 16 = pre F false 16 := rfl
theorem right_pre15 (F : Family) : pre F true 15 = pre F false 17 := rfl

theorem seam_join {F : Family} (valid : IsPacking 33 F) :
    Joinable (base F) (endpoint valid false) (endpoint valid true) := by
  constructor
  · ext r
    rw [Finset.mem_inter,endpoint_first,endpoint_second]
    change (r ∈ pre F false 16 ∨ (r,16) ∈ covered (normalized F false)) ∧
      (r ∈ pre F true 16 ∨ (r,16) ∈ covered (normalized F true)) ↔ r ∈ pre F false 16
    rw [right_pre16]
    have disj := @opposite_disjoint F valid r 16 (by decide)
    change ((r,16) ∈ covered (normalized F false) → (r,16) ∈ covered (normalized F true) → False) at disj
    tauto
  · ext r
    rw [Finset.mem_inter,endpoint_second,endpoint_first]
    change (r ∈ pre F false 17 ∨ (r,17) ∈ covered (normalized F false)) ∧
      (r ∈ pre F true 15 ∨ (r,15) ∈ covered (normalized F true)) ↔ r ∈ pre F false 17
    rw [right_pre15]
    have disj := @opposite_disjoint F valid r 17 (by decide)
    change ((r,17) ∈ covered (normalized F false) → (r,15) ∈ covered (normalized F true) → False) at disj
    tauto

theorem seam_missing {F : Family} (valid : IsPacking 33 F) :
    Finset.range 17 \ ((endpoint valid false).first ∪ (endpoint valid true).second) =
      holeRows F false 16 ∧
    Finset.range 17 \ ((endpoint valid false).second ∪ (endpoint valid true).first) =
      holeRows F false 17 := by
  constructor
  · ext r
    by_cases hr : r < 17
    · have hit := registered_split valid 16 r 16 (by decide)
      have on : world 16 false (r,16) ∈ board 33 := mem_board.mpr ⟨by change 16+r<33; omega,by change 16<33; decide⟩
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,endpoint_first,
        endpoint_second,holeRows,Finset.mem_filter,holes,on,pre_at]
      change ¬((16+r ∈ actualMask F 16 16 ∨ (r,16) ∈ covered (normalized F false)) ∨
        16+r ∈ actualMask F 16 16 ∨ (r,16) ∈ covered (normalized F true)) ↔ (16+r,16) ∉ covered F
      tauto
    · simp [holeRows,hr]
  · ext r
    by_cases hr : r < 17
    · have hit := registered_split valid 16 r 17 (by decide)
      have on : world 16 false (r,17) ∈ board 33 := mem_board.mpr ⟨by change 16+r<33; omega,by change 17<33; decide⟩
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,endpoint_second,
        endpoint_first,holeRows,Finset.mem_filter,holes,on,pre_at]
      change ¬((16+r ∈ actualMask F 16 17 ∨ (r,17) ∈ covered (normalized F false)) ∨
        16+r ∈ actualMask F 16 17 ∨ (r,15) ∈ covered (normalized F true)) ↔ (16+r,17) ∉ covered F
      tauto
    · simp [holeRows,hr]

theorem seam_missing_card {F : Family} (valid : IsPacking 33 F) :
    newHoles (Finset.range 17) (endpoint valid false) (endpoint valid true) =
      (holeRows F false 16).card + (holeRows F false 17).card := by
  rw [newHoles,(seam_missing valid).1,(seam_missing valid).2]

/-- Package the two physical witnesses while the layer and cost families are
still variables. The proof works for any pair of finite state layers. -/
private theorem abstract_acceptance (core : Finset Nat) (base : Seam) (B : Nat)
    (A K : Bool → Layer Seam) (s : Bool → Seam) (c : Bool → Nat)
    (actual : ∀ v, (s v,c v) ∈ A v) (keep : ∀ v, Covers (K v) (A v))
    (join : Joinable base (s false) (s true))
    (cost : joinedCost core (s false) (s true) (c false) (c true) ≤ B) :
    Accepts core base B (K false) (K true) := by
  apply accepts_of_covers (keep false) (keep true)
  exact ⟨(s false,c false),actual false,(s true,c true),actual true,join,cost⟩

def halfLayer (F : Family) (rev prune : Bool) : Layer Seam :=
  run prune (steps F rev (width rev) 0) (seed F rev)

theorem covers_half (F : Family) (rev : Bool) :
    Covers (halfLayer F rev true) (halfLayer F rev false) :=
  run_covers (steps F rev (width rev) 0)
    (show Covers (seed F rev) (seed F rev) from fun p hp => ⟨p,hp,rfl,le_rfl⟩)

/-- The two physical endpoints really occur, with the exact charges and no
new seam collision. Minimum-cost pruning preserves their acceptance. -/
theorem registered_acceptance {F : Family} (valid : IsPacking 33 F) (budget : Nat)
    (bound : coreCost F false 16 0 + coreCost F true 15 0 +
      ((holeRows F false 16).card + (holeRows F false 17).card) ≤ budget) :
    Accepts (Finset.range 17) (base F) budget (halfLayer F false true) (halfLayer F true true) := by
  have actual (rev : Bool) : (endpoint valid rev,coreCost F rev (width rev) 0) ∈ halfLayer F rev false :=
    registered_half valid rev
  have cost : joinedCost (Finset.range 17) (endpoint valid false) (endpoint valid true)
      (coreCost F false 16 0) (coreCost F true 15 0) ≤ budget := by
    simpa only [joinedCost,seam_missing_card valid] using bound
  exact abstract_acceptance (Finset.range 17) (base F) budget
    (fun rev => halfLayer F rev false) (fun rev => halfLayer F rev true) (endpoint valid)
    (fun rev => coreCost F rev (width rev) 0) actual (covers_half F) (seam_join valid) cost

end CapDP.LowerPhysical
