import LowerJoin

/-! Count the original lower holes by the two outer sweeps and the seam.
The bridge also records the pointwise implications of a clear middle cross. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot CapDP.LowerTransfer

def lowerHoles (F : Family) : Tile := (holes 33 F).filter (fun p => 16 ≤ p.1)
def columnPoints (F : Family) (c : Nat) : Tile :=
  (holeRows F false c).image (fun r => (16+r,c))

theorem mem_columnPoints (F : Family) (r c j : Nat) :
    (r,j) ∈ columnPoints F c ↔ (r,j) ∈ lowerHoles F ∧ c=j := by
  constructor
  · intro hp
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hp
    have er : 16+u=r := congrArg Prod.fst eq
    have ec : c=j := congrArg Prod.snd eq
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hu
    change (16+u,c) ∈ holes 33 F at h
    exact ⟨Finset.mem_filter.mpr ⟨by simpa only [er,ec] using h,by change 16≤r; omega⟩,ec⟩
  · rintro ⟨hp,ec⟩
    subst c
    obtain ⟨hit,ge⟩ := Finset.mem_filter.mp hp
    have bd := mem_board.mp (Finset.mem_sdiff.mp hit).1
    change 16 ≤ r at ge
    change r < 33 ∧ j < 33 at bd
    have eq : 16+(r-16)=r := by omega
    refine Finset.mem_image.mpr ⟨r-16,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,?_⟩
    · change (16+(r-16),j) ∈ holes 33 F
      rwa [eq]
    · rw [eq]

theorem lower_columns (F : Family) :
    (Finset.range 33).biUnion (columnPoints F) = lowerHoles F := by
  ext p
  obtain ⟨r,c⟩ := p
  constructor
  · intro h
    obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp h
    exact ((mem_columnPoints F r j c).mp hit).1
  · intro h
    have hc := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_range.mpr hc,(mem_columnPoints F r c c).mpr ⟨h,rfl⟩⟩

theorem lower_column_count (F : Family) :
    (lowerHoles F).card = ∑ c ∈ Finset.range 33, (holeRows F false c).card := by
  rw [←lower_columns]
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint (columnPoints F) := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,v⟩ x y
    exact ne (((mem_columnPoints F r c v).mp x).2.trans ((mem_columnPoints F r j v).mp y).2.symm)
  rw [Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.card_image_of_injective
  intro r u eq
  have e : 16+r=16+u := congrArg Prod.fst eq
  omega

def countFrom (f : Nat → Nat) (rev : Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,c => f (absCol rev c) + countFrom f rev n (c+1)

theorem holeRows_abs (F : Family) (rev : Bool) (c : Nat) :
    holeRows F rev c = holeRows F false (absCol rev c) := by rfl

theorem cost_absolute (F : Family) (rev : Bool) (n c : Nat) :
    coreCost F rev n c = countFrom (fun j => (holeRows F false j).card) rev n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [coreCost,countFrom,holeRows_abs F rev c,ih]

def columnSum (f : Nat → Nat) (n : Nat) : Nat := ∑ i ∈ Finset.range n, f i

theorem prefix_succ (f : Nat → Nat) (n : Nat) : columnSum f (n+1) = columnSum f n + f n := by
  exact Finset.sum_range_succ _ _

theorem forward_prefix (f : Nat → Nat) (n c : Nat) :
    columnSum f c + countFrom f false n c = columnSum f (c+n) := by
  induction n generalizing c with
  | zero => simp [countFrom]
  | succ n ih =>
    have h := ih (c+1)
    rw [prefix_succ] at h
    change columnSum f c + (f c + countFrom f false n (c+1)) = columnSum f (c+(n+1))
    rw [show c+(n+1)=c+1+n by omega]
    omega

theorem backward_prefix (f : Nat → Nat) (n c : Nat) (fit : c+n ≤ 33) :
    countFrom f true n c + columnSum f (33-c-n) = columnSum f (33-c) := by
  induction n generalizing c with
  | zero => simp [countFrom]
  | succ n ih =>
    have h := ih (c+1) (by omega)
    have next : 33-(c+1)=32-c := by omega
    have rest : 33-(c+1)-n=33-c-(n+1) := by omega
    rw [rest,next] at h
    have p := prefix_succ f (32-c)
    rw [show 32-c+1=33-c by omega] at p
    change (f (32-c) + countFrom f true n (c+1)) + columnSum f (33-c-(n+1)) = columnSum f (33-c)
    omega

theorem prefix_zero (f : Nat → Nat) : columnSum f 0 = 0 := by simp [columnSum]

/-- The two sweep intervals meet at columns sixteen and seventeen. -/
theorem account (f : Nat → Nat) :
    countFrom f false 16 0 + countFrom f true 15 0 + (f 16 + f 17) =
      ∑ c ∈ Finset.range 33, f c := by
  have left := forward_prefix f 16 0
  rw [prefix_zero] at left
  change 0 + countFrom f false 16 0 = columnSum f 16 at left
  have right := backward_prefix f 15 0 (by decide)
  change countFrom f true 15 0 + columnSum f 18 = columnSum f 33 at right
  have a := prefix_succ f 16
  have b := prefix_succ f 17
  change columnSum f 17 = columnSum f 16 + f 16 at a
  change columnSum f 18 = columnSum f 17 + f 17 at b
  change _ = columnSum f 33
  omega

theorem full_lower_ledger (F : Family) :
    coreCost F false 16 0 + coreCost F true 15 0 +
      ((holeRows F false 16).card + (holeRows F false 17).card) = (lowerHoles F).card := by
  rw [cost_absolute,cost_absolute,lower_column_count]
  exact account _

theorem top_lower_partition (F : Family) :
    ((holes 33 F).filter (fun p => p.1 < 16)).card + (lowerHoles F).card = (holes 33 F).card := by
  let T := (holes 33 F).filter (fun p => p.1 < 16)
  have disj : Disjoint T (lowerHoles F) := by
    apply Finset.disjoint_left.mpr
    intro p a b
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp b).2) (Finset.mem_filter.mp a).2
  have cover : T ∪ lowerHoles F = holes 33 F := by
    ext p
    simp only [T,lowerHoles,Finset.mem_union,Finset.mem_filter]
    by_cases h : p.1 < 16
    · tauto
    · have h' : 16 ≤ p.1 := by omega
      tauto
  calc
    _ = (T ∪ lowerHoles F).card := (Finset.card_union_of_disjoint disj).symm
    _ = _ := congrArg Finset.card cover

theorem registered_lower_budget {F : Family} (valid : IsPacking 33 F) (budget : Nat)
    (bound : (lowerHoles F).card ≤ budget) :
    Accepts (Finset.range 17) (base F) budget
      (halfLayer F false true) (halfLayer F true true) := by
  apply registered_acceptance valid budget
  rwa [full_lower_ledger]

theorem no_row_zero (F : Family) (rev : Bool) (c : Nat)
    (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) : 0 ∉ holeRows F rev c := by
  intro h
  exact clear _ (Finset.mem_filter.mp h).2 rfl

theorem no_seam_column (F : Family) (clear : ∀ p ∈ holes 33 F, p.2 ≠ 16) :
    holeRows F false 16 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact clear _ (Finset.mem_filter.mp hr).2 rfl

theorem q3443_axis_restrictions {F : Family} (valid : IsPacking 33 F)
    (clearRow : ∀ p ∈ holes 33 F, p.1 ≠ 16) (clearCol : ∀ p ∈ holes 33 F, p.2 ≠ 16) :
    Finset.range 17 \ ((endpoint valid false).first ∪ (endpoint valid true).second) = ∅ ∧
    0 ∉ Finset.range 17 \ ((endpoint valid false).second ∪ (endpoint valid true).first) ∧
    ∀ rev c, 0 ∉ holeRows F rev c := by
  rw [(seam_missing valid).1,(seam_missing valid).2,no_seam_column F clearCol]
  exact ⟨rfl,no_row_zero F false 17 clearRow,fun rev c => no_row_zero F rev c clearRow⟩

end CapDP.LowerPhysical
