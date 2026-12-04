import UpperSeam

/-! A height-16 weighted envelope with two holes allowed per measured half
implies the unconditional five-hole bound for the original upper cap. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.RowMachine CapDP.SymbolicImage CapDP.PhysicalImage
open CapDP.WeightedImage CapDP.WeightedPhysical CapDP.WeightedSeam
open CapDP.LowerPhysical (absCol width)

def topHoles (F : Family) : Tile := (holes 33 F).filter (fun p => p.1<16)
def columnPoints (F : Family) (c : Nat) : Tile :=
  (localHoles F false c).image (fun r => (r,c))

theorem mem_columnPoints (F : Family) (r c j : Nat) :
    (r,j) ∈ columnPoints F c ↔ (r,j) ∈ topHoles F ∧ c=j := by
  constructor
  · intro hit
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hit
    have er : u=r := congrArg Prod.fst eq
    have ec : c=j := congrArg Prod.snd eq
    subst u
    subst j
    obtain ⟨row,hole⟩ := Finset.mem_filter.mp hu
    exact ⟨Finset.mem_filter.mpr ⟨hole,Finset.mem_range.mp row⟩,rfl⟩
  · rintro ⟨hp,rfl⟩
    obtain ⟨hole,hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hole⟩,rfl⟩

theorem top_count (F : Family) :
    (topHoles F).card=∑ c ∈ Finset.range 33, (localHoles F false c).card := by
  have cover : (Finset.range 33).biUnion (columnPoints F) = topHoles F := by
    ext p
    obtain ⟨r,c⟩ := p
    constructor
    · intro h
      obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp h
      exact ((mem_columnPoints ..).mp hit).1
    · intro h
      have hc := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2
      exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_range.mpr hc,(mem_columnPoints ..).mpr ⟨h,rfl⟩⟩
  rw [←cover]
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint (columnPoints F) := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,v⟩ x y
    exact ne (((mem_columnPoints F r c v).mp x).2.trans ((mem_columnPoints F r j v).mp y).2.symm)
  rw [Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.card_image_of_injective
  intro r t eq
  exact congrArg Prod.fst eq

theorem ledger {F : Family} (valid : IsPacking 33 F) :
    costFrom F false 16 0 + costFrom F true 15 0 +
      vacancies 16 (finish valid false) (finish valid true)=(topHoles F).card := by
  rw [seam_card,top_count]
  exact CapDP.LowerPhysical.account (fun c => (localHoles F false c).card)

def Inclusion (child : Children) (src dst charge : Nat) : Prop :=
  ∀ (ins outs : List PairDigit) (gs : List Digit),
    ImagePath (freeLayout 16) 0 ins gs outs → cost (freeLayout 16) ins gs=charge →
    Reads child src ins → Reads child dst outs

theorem direct_inclusion (child : Children) (dead : ∀ i, child 0 i=0) (src dst charge : Nat)
    (checked : direct child (freeLayout 16) ⟨src,dst,0⟩ charge=true) : Inclusion child src dst charge := by
  intro ins outs gs path eq input
  exact direct_path child dead path checked eq.symm input

theorem indexed_inclusion (child : Children) (dead : ∀ i, child 0 i=0)
    (contexts : Array CapDP.IndexedImage.Context) (work : Array Work) (hints : CapDP.IndexedImage.Hints)
    (pass : ∀ i<work.size, checkedAt child contexts work hints i=true) (ctx idx src dst charge : Nat)
    (spell : CapDP.IndexedImage.Spells contexts ctx (freeLayout 16))
    (root : work[idx]?=some ⟨ctx,charge,⟨src,dst,0⟩⟩) : Inclusion child src dst charge := by
  intro ins outs gs path eq input
  exact CapDP.WeightedImage.indexed_path child dead contexts work hints pass path spell root eq.symm input

structure Envelope where
  child : Children
  dead : ∀ i, child 0 i=0
  root : Nat → Nat → Nat
  initial : Reads child (root 0 0) (stateWord 16 (pending emptyGroup emptyGroup))
  layer : ∀ (j used extra : Nat), j<16 → used+extra≤2 →
    Inclusion child (root j used) (root (j+1) (used+extra)) extra
  low : ∀ (rev : Bool) (b : Nat), b<2 → root (width rev) b=0
  seam : excluded child (seamLayout 16) (root 16 2) (root 15 2) 0=true

theorem follow {F : Family} (valid : IsPacking 33 F) (cert : Envelope) (rev : Bool) (n c paid : Nat)
    (scope : c+n≤width rev) (budget : paid+costFrom F rev n c≤2)
    (input : Reads cert.child (cert.root c paid) (stateWord 16 (state valid rev c))) :
    Reads cert.child (cert.root (c+n) (paid+costFrom F rev n c)) (stateWord 16 (state valid rev (c+n))) := by
  induction n generalizing c paid with
  | zero => simpa only [costFrom,CapDP.LowerPhysical.countFrom,Nat.add_zero] using input
  | succ n ih =>
    have hc : c<width rev := by omega
    have hw : width rev≤16 := by cases rev <;> decide
    have enough := budget
    rw [cost_succ] at enough
    let fee := (localHoles F rev c).card
    have feeBound : paid+fee≤2 := by dsimp [fee]; omega
    have path := actual_path 16 (by decide) (state valid rev c) (grp valid rev c) (grp_in valid rev c hc)
      (group_clear valid rev c).1 (group_clear valid rev c).2
    have realCost := exact_column_cost 16 (state valid rev c) (grp valid rev c)
    rw [registered_charge valid rev c hc] at realCost
    have moved := cert.layer c paid fee (by omega) feeBound _ _ _ path realCost input
    rw [step_state valid rev c] at moved
    have rest := ih (c+1) (paid+fee) (by omega) (by dsimp [fee]; omega) moved
    have ep : c+1+n=c+(n+1) := by omega
    have total : paid+fee+costFrom F rev n (c+1)=paid+costFrom F rev (n+1) c := by
      rw [cost_succ]
      dsimp [fee]
      omega
    rwa [ep,total] at rest

theorem end_readable {F : Family} (valid : IsPacking 33 F) (cert : Envelope) (rev : Bool)
    (bound : costFrom F rev (width rev) 0≤2) :
    Reads cert.child (cert.root (width rev) (costFrom F rev (width rev) 0)) (stateWord 16 (finish valid rev)) := by
  have input : Reads cert.child (cert.root 0 0) (stateWord 16 (state valid rev 0)) := by
    rw [start_state]
    exact cert.initial
  have result := follow valid cert rev (width rev) 0 0 (by simp only [Nat.zero_add,le_refl])
    (by simpa only [Nat.zero_add] using bound) input
  simpa only [Nat.zero_add] using result

theorem two_per_half {F : Family} (valid : IsPacking 33 F) (cert : Envelope) (rev : Bool) :
    2≤costFrom F rev (width rev) 0 := by
  by_contra! small
  have read := end_readable valid cert rev (Nat.le_of_lt small)
  rw [cert.low rev _ small] at read
  exact dead_rejects cert.child cert.dead _ read

private theorem four_hole_split (w e seam : Nat) (west : 2≤w) (east : 2≤e)
    (small : w+e+seam<5) : w=2 ∧ e=2 ∧ seam=0 := by omega

/-- The actual packing is arbitrary and may place tiles across either measured seam column. -/
theorem top_at_least_five (cert : Envelope) {F : Family} (valid : IsPacking 33 F) :
    5≤((holes 33 F).filter (fun p => p.1<16)).card := by
  change 5≤(topHoles F).card
  by_contra! small
  have budget : costFrom F false 16 0+costFrom F true 15 0+
      vacancies 16 (finish valid false) (finish valid true)<5 := calc
    _ = (topHoles F).card := ledger valid
    _ < 5 := small
  obtain ⟨westEq,eastEq,seamEq⟩ := four_hole_split (costFrom F false 16 0) (costFrom F true 15 0)
    (vacancies 16 (finish valid false) (finish valid true))
    (two_per_half valid cert false) (two_per_half valid cert true) budget
  have wr := end_readable valid cert false westEq.le
  have er := end_readable valid cert true eastEq.le
  change Reads cert.child (cert.root 16 (costFrom F false 16 0)) _ at wr
  change Reads cert.child (cert.root 15 (costFrom F true 15 0)) _ at er
  rw [westEq] at wr
  rw [eastEq] at er
  apply actual_excludes 16 _ _ (physical_clear valid).1 (physical_clear valid).2 cert.child cert.dead _ _ wr er
  rw [seamEq]
  exact cert.seam

end CapDP.UpperChart
