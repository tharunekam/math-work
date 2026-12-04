import LowerLedger

/-! Regional constraints of the q3443 lower geometry and their raw physical
clear-row transfer. All charges here count actual holes of the packing. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.LowerTransfer

theorem registered_cap_remainder {F : Family} (valid : IsPacking 33 F) (m : Nat)
    (all : (holes 33 F).card = 14) (cap : ((holes 33 F).filter (fun p => p.1 < 16)).card=m) :
    Accepts (Finset.range 17) (base F) (14-m)
      (halfLayer F false true) (halfLayer F true true) := by
  apply registered_lower_budget valid
  have eq := top_lower_partition F
  omega

theorem selected_columns (F : Family) (P : Nat → Prop) [DecidablePred P] :
    ((lowerHoles F).filter (fun p => P p.2)).card =
      ∑ c ∈ Finset.range 33, if P c then (holeRows F false c).card else 0 := by
  let A : Nat → Tile := fun c => if P c then columnPoints F c else ∅
  have sub (c : Nat) : A c ⊆ columnPoints F c := by by_cases h : P c <;> simp [A,h]
  have all : (Finset.range 33).biUnion A = (lowerHoles F).filter (fun p => P p.2) := by
    ext p
    obtain ⟨r,j⟩ := p
    constructor
    · intro h
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hh,eq⟩ := (mem_columnPoints F r c j).mp (sub c hc)
      have yes : P c := by by_contra no; simp [A,no] at hc
      exact Finset.mem_filter.mpr ⟨hh,eq ▸ yes⟩
    · intro h
      obtain ⟨hh,yes⟩ := Finset.mem_filter.mp h
      have h33 := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1).2
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_range.mpr h33,?_⟩
      simpa only [A,if_pos yes] using (mem_columnPoints F r j j).mpr ⟨hh,rfl⟩
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint A := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,v⟩ x y
    exact ne (((mem_columnPoints F r c v).mp (sub c x)).2.trans
      ((mem_columnPoints F r j v).mp (sub j y)).2.symm)
  rw [←all,Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases yes : P c
  · simp only [A,if_pos yes,columnPoints]
    apply Finset.card_image_of_injective
    intro r u eq
    have e : 16+r=16+u := congrArg Prod.fst eq
    omega
  · simp [A,yes]

theorem cut_ledger (F : Family) :
    coreCost F false 16 0 = ((lowerHoles F).filter (fun p => p.2 < 16)).card ∧
    coreCost F true 15 0 + (holeRows F false 17).card =
      ((lowerHoles F).filter (fun p => 16 < p.2)).card := by
  have cut (f : Nat → Nat) (n : Nat) (hn : n ≤ 33) :
      (∑ c ∈ Finset.range 33, if c < n then f c else 0) = columnSum f n := by
    have es : (Finset.range 33).filter (fun c => c<n) = Finset.range n := by
      ext c
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [←Finset.sum_filter,es]
    rfl
  have left (f : Nat → Nat) : countFrom f false 16 0 =
      ∑ c ∈ Finset.range 33, if c < 16 then f c else 0 := by
    rw [cut _ _ (by decide)]
    simpa only [prefix_zero,Nat.zero_add] using forward_prefix f 16 0
  have right (f : Nat → Nat) : countFrom f true 15 0 + f 17 =
      ∑ c ∈ Finset.range 33, if 16 < c then f c else 0 := by
    have sum : columnSum f 33 = (∑ c ∈ Finset.range 33, if c < 17 then f c else 0) +
        (∑ c ∈ Finset.range 33, if 16<c then f c else 0) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : c < 17
      · simp [h,show ¬16<c by omega]
      · simp [h,show 16<c by omega]
    rw [cut _ _ (by decide)] at sum
    have back := backward_prefix f 15 0 (by decide)
    change countFrom f true 15 0 + columnSum f 18 = columnSum f 33 at back
    have s := prefix_succ f 17
    change columnSum f 18 = columnSum f 17 + f 17 at s
    omega
  constructor
  · rw [cost_absolute,selected_columns F (fun c => c<16)]
    exact left _
  · rw [cost_absolute,selected_columns F (fun c => 16<c)]
    exact right _

theorem strict_lower (F : Family) (clearRow : ∀ p ∈ holes 33 F, p.1 ≠ 16) :
    lowerHoles F = (holes 33 F).filter (fun p => 16 < p.1) := by
  ext p
  simp only [lowerHoles,Finset.mem_filter]
  constructor
  · rintro ⟨h,ge⟩
    have ne := clearRow _ h
    exact ⟨h,by omega⟩
  · rintro ⟨h,gt⟩
    exact ⟨h,by omega⟩

def clearEdges (pool : List GeometryTransfer.Group) (after : Finset Nat) (s : Seam) : Layer Seam :=
  ((groups pool).filter fun g => LowerBits.allowed s after g ∧ 0 ∈ s.first ∪ g.first).image
    fun g => (LowerBits.newState s after g,LowerBits.charge s g)

theorem registered_clear_edge {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) :
    (state valid rev (c+1),(holeRows F rev c).card) ∈
      clearEdges (tilesAt 15) (pre F rev (c+2)) (state valid rev c) := by
  have must : 0 ∈ (state valid rev c).first ∪ (grp valid rev c).first := by
    by_contra no
    have h := no_row_zero F rev c clear
    rw [←registered_charge_rows valid rev c hc] at h
    exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by decide),no⟩)
  apply Finset.mem_image.mpr
  exact ⟨_,Finset.mem_filter.mpr ⟨grp_in valid rev c hc,registered_allowed valid rev c,must⟩,
    Prod.ext (registered_next valid rev c) (congrArg Finset.card (registered_charge_rows valid rev c hc))⟩

def clearSteps (F : Family) (rev : Bool) : Nat → Nat → List (Seam → Layer Seam)
  | 0,_ => []
  | n+1,c => clearEdges (tilesAt 15) (pre F rev (c+2)) :: clearSteps F rev n (c+1)

theorem clear_follow {F : Family} (valid : IsPacking 33 F) (rev : Bool) (n c : Nat)
    (bound : c+n ≤ width rev) (start : Layer Seam) (paid : Nat)
    (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) (hstart : (state valid rev c,paid) ∈ start) :
    (state valid rev (c+n),paid+coreCost F rev n c) ∈
      run false (clearSteps F rev n c) start := by
  induction n generalizing c start paid with
  | zero => simpa [run,clearSteps,coreCost] using hstart
  | succ n ih =>
    have edge := registered_clear_edge valid rev c (by omega) clear
    have next : (state valid rev (c+1),paid+(holeRows F rev c).card) ∈
        extend start (clearEdges (tilesAt 15) (pre F rev (c+2))) :=
      Finset.mem_biUnion.mpr ⟨_,hstart,Finset.mem_image.mpr ⟨_,edge,rfl⟩⟩
    have finish := ih (c+1) (by omega) _ _ next
    simpa only [clearSteps,run,Bool.false_eq_true,↓reduceIte,coreCost,Nat.add_assoc,
      show c+1+n=c+(n+1) by omega] using finish

theorem registered_clear_half {F : Family} (valid : IsPacking 33 F) (rev : Bool)
    (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) :
    (endpoint valid rev,coreCost F rev (width rev) 0) ∈
      run false (clearSteps F rev (width rev) 0) (seed F rev) := by
  have initial : (state valid rev 0,0) ∈ seed F rev := by simp [state,seed,lag,PhysicalProjection.aged,emptyGroup]
  simpa using clear_follow valid rev (width rev) 0 (by omega) (seed F rev) 0 clear initial

/-- This predicate keeps large concrete iterators outside
the elaboration of a purely logical pair of witnesses. -/
def RegionalPair (base : Seam) (L R : Layer Seam) : Prop :=
  ∃ l : Seam × Nat, l ∈ L ∧ ∃ r : Seam × Nat, r ∈ R ∧ Joinable base l.1 r.1 ∧ l.2 ≤ 4 ∧
    r.2 + (Finset.range 17 \ (l.1.second ∪ r.1.first)).card ≤ 3 ∧
    Finset.range 17 \ (l.1.first ∪ r.1.second) = ∅ ∧
    0 ∉ Finset.range 17 \ (l.1.second ∪ r.1.first)

private theorem kept_regional_pair (base l r : Seam) (lc rc : Nat)
    (L R K M : Layer Seam) (left : Covers K L) (right : Covers M R)
    (lm : (l,lc) ∈ L) (rm : (r,rc) ∈ R) (join : Joinable base l r)
    (west : lc ≤ 4) (east : rc+(Finset.range 17 \ (l.second ∪ r.first)).card ≤ 3)
    (empty : Finset.range 17 \ (l.first ∪ r.second) = ∅)
    (axis : 0 ∉ Finset.range 17 \ (l.second ∪ r.first)) : RegionalPair base K M := by
  obtain ⟨a,ha,ak,ac⟩ := left (l,lc) lm
  obtain ⟨b,hb,bk,bc⟩ := right (r,rc) rm
  change a.1=l at ak
  change b.1=r at bk
  change a.2≤lc at ac
  change b.2≤rc at bc
  refine ⟨a,ha,b,hb,?_,ac.trans west,?_,?_,?_⟩
  · simpa only [ak,bk] using join
  · rw [ak,bk]
    omega
  · simpa only [ak,bk] using empty
  · simpa only [ak,bk] using axis

private theorem abstract_regional_pair (base : Seam) (A K : Bool → Layer Seam)
    (s : Bool → Seam) (cost : Bool → Nat)
    (points : ∀ v, (s v,cost v) ∈ A v) (keep : ∀ v, Covers (K v) (A v))
    (join : Joinable base (s false) (s true)) (west : cost false ≤ 4)
    (east : cost true+(Finset.range 17 \ ((s false).second ∪ (s true).first)).card ≤ 3)
    (empty : Finset.range 17 \ ((s false).first ∪ (s true).second) = ∅)
    (axis : 0 ∉ Finset.range 17 \ ((s false).second ∪ (s true).first)) :
    RegionalPair base (K false) (K true) :=
  kept_regional_pair base (s false) (s true) (cost false) (cost true) (A false) (A true)
    (K false) (K true) (keep false) (keep true) (points false) (points true) join west east empty axis

def clearLayer (F : Family) (rev prune : Bool) : Layer Seam :=
  run prune (clearSteps F rev (width rev) 0) (seed F rev)

theorem covers_clear (F : Family) (rev : Bool) :
    Covers (clearLayer F rev true) (clearLayer F rev false) :=
  run_covers (clearSteps F rev (width rev) 0)
    (show Covers (seed F rev) (seed F rev) from fun p hp => ⟨p,hp,rfl,le_rfl⟩)

theorem q3443_lower_pair {F : Family} (valid : IsPacking 33 F)
    (clearRow : ∀ p ∈ holes 33 F, p.1 ≠ 16) (clearCol : ∀ p ∈ holes 33 F, p.2 ≠ 16)
    (west : (((holes 33 F).filter (fun p => 16 < p.1)).filter (fun p => p.2 < 16)).card = 4)
    (east : (((holes 33 F).filter (fun p => 16 < p.1)).filter (fun p => 16 < p.2)).card = 3) :
    RegionalPair (base F) (clearLayer F false true) (clearLayer F true true) := by
  have actual (rev : Bool) : (endpoint valid rev,coreCost F rev (width rev) 0) ∈ clearLayer F rev false :=
    registered_clear_half valid rev clearRow
  obtain ⟨w,e⟩ := cut_ledger F
  rw [strict_lower F clearRow,west] at w
  rw [strict_lower F clearRow,east] at e
  obtain ⟨no16,no0,_⟩ := q3443_axis_restrictions valid clearRow clearCol
  have bound : coreCost F true 15 0 +
      (Finset.range 17 \ ((endpoint valid false).second ∪ (endpoint valid true).first)).card ≤ 3 := by
    rw [(seam_missing valid).2]
    exact e.le
  exact abstract_regional_pair (base F) (fun rev => clearLayer F rev false)
    (fun rev => clearLayer F rev true) (endpoint valid) (fun rev => coreCost F rev (width rev) 0)
    actual (covers_clear F) (seam_join valid) w.le bound no16 no0

end CapDP.LowerPhysical
