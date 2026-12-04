import PhysicalStack
import Forced14Data

set_option maxHeartbeats 150000

/-! Every registered packing induces all fourteen measured columns, with both spill rows.
The chart certifies a four-pair classification of the complete northwest 17-square. -/
namespace CapDP.ForcedCornerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.PhysicalImage CapDP.RowGeometry
open CapDP.SymbolicImage CapDP.WeightedImage CapDP.WeightedPhysical
open CapDP.Forced14 (root child mask row layoutFrom)

def northwestHoles (F : Family) : Tile :=
  (holes 33 F).filter (fun p => p.1<17 ∧ p.2<17)

def decode (v : Nat) : Cell := (v/16,v%16)
def labels (H : Tile) : Finset Nat := (Finset.range 256).filter (fun v => decode v∈H)
def listed (H : Tile) : Prop :=
  H={(0,0),(0,2)} ∨ H={(0,0),(2,0)} ∨ H={(0,3),(3,2)} ∨ H={(2,3),(3,0)}

theorem decode_inj : Function.Injective decode := by
  intro a b h
  have q : a/16=b/16 := congrArg Prod.fst h
  have r : a%16=b%16 := congrArg Prod.snd h
  omega

theorem whole_physical (H : Tile) (small : H.card≤2)
    (hits : ∀ k : Fin 8, CornerTransversals.meets (labels H) k=true) : listed H := by
  let P := (labels H).image decode
  have sub : P ⊆ H := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hv).2
  have sz : P.card=(labels H).card := Finset.card_image_of_injective _ decode_inj
  have lim : (labels H).card≤2 := by
    have le := Finset.card_le_card sub
    omega
  have allowed := CornerTransversals.whole_set (labels H) lim hits
  have two : (labels H).card=2 := by
    rcases allowed with h | h | h | h <;> rw [h] <;> decide
  have eq : P=H := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [←eq]
  rcases allowed with h | h | h | h
  · apply Or.inl
    simp [P,h,decode]
  · apply Or.inr
    apply Or.inl
    simp [P,h,decode]
  · apply Or.inr
    apply Or.inr
    apply Or.inl
    simp [P,h,decode]
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    simp [P,h,decode]

structure Certificate where
  start : ∀ k : Fin 8, Reads child (root k 0 0) (List.replicate 16 0)
  layer : ∀ (k : Fin 8) (j b d : Nat), j<14 → b+d≤2 →
    direct child (Forced14.layout (mask k j)) ⟨root k j b,root k (j+1) (b+d),0⟩ d=true
  stop : ∀ (k : Fin 8) (b : Fin 3), root k 14 b=0

theorem bit_origin : ∀ (k : Fin 8) (c : Fin 14) (r : Fin 16),
    (mask k c).testBit r=true → r.val<14 ∧ 16*r.val+c.val∈CornerTransversals.clause k :=
  by decide +kernel

private theorem rowLabels (m n c : Nat) (s : Boundary) (g : Gp)
    (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle)
    (inside : c+n≤16) (forced : ∀ r<16, m.testBit r=true → r∈s.now∪g.first) :
    Labels (layoutFrom m n c) (sample (carryDigit s) n c)
      (sample (digit g) n c) (sample (carryDigit (advance s g)) n c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    have old := allowed_row 14 c ((s.now∪g.first)∩Finset.range 14) none false s g
      ⟨lo,hi,rfl⟩ (Or.inl rfl)
    have good : Allowed (row m c) (carryDigit s c) (digit g c) := by
      refine ⟨old.1,old.2.1,?_⟩
      by_cases mark : m.testBit c=true
      · right
        rw [current_bit]
        simp [row,mark,forced c (by omega) mark]
      · left
        simp [row,mark]
    exact ⟨good,next_digit s g c,ih (c+1) (by omega)⟩

private theorem sameWord (m n c : Nat) (g : Gp) :
    word (layoutFrom m n c) (sample (digit g) n c) =
    word (freeLayoutFrom 14 n c) (sample (digit g) n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (c+1))

private theorem sameCost (m n c : Nat) (s : Boundary) (g : Gp) :
    cost (layoutFrom m n c) (sample (carryDigit s) n c) (sample (digit g) n c) =
    cost (freeLayoutFrom 14 n c) (sample (carryDigit s) n c) (sample (digit g) n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact congrArg (Nat.add _) (ih (c+1))

theorem actual_forced_path (m : Nat) (s : Boundary) (g : Gp) (hg : g∈groups (tilesAt 14))
    (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle)
    (forced : ∀ r<16, m.testBit r=true → r∈s.now∪g.first) :
    ImagePath (Forced14.layout m) 0 (stateWord 14 s) (sample (digit g) 16 0)
      (stateWord 14 (advance s g)) := by
  have physical := (image_characterization ..).mp (actual_path 14 (by decide) s g hg lo hi)
  apply (image_characterization ..).mpr
  refine ⟨rowLabels m 16 0 s g lo hi (by decide) forced,?_⟩
  exact (sameWord m 16 0 g).symm ▸ physical.2

def columnRows (F : Family) (c : Nat) : Rows :=
  (Finset.range 14).filter (fun r => (r,c)∉covered F)

def columnPoints (F : Family) (c : Nat) : Tile :=
  (columnRows F c).image (fun r => (r,c))

def seen (F : Family) (n : Nat) : Tile := (Finset.range n).biUnion (columnPoints F)

theorem mem_points (F : Family) (r c j : Nat) : (r,j)∈columnPoints F c ↔
    r<14 ∧ (r,c)∉covered F ∧ j=c := by
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp h
    have er : v=r := congrArg Prod.fst eq
    have ec : c=j := congrArg Prod.snd eq
    subst v
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2,ec.symm⟩
  · rintro ⟨hr,hh,rfl⟩
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hh⟩,rfl⟩

theorem mem_inside (F : Family) (r c : Nat) (hr : r<14) (hc : c<14) :
    (r,c)∈northwestHoles F ↔ (r,c)∉covered F := by
  have hb : (r,c)∈board 33 := mem_board.mpr ⟨by omega,by omega⟩
  simp [northwestHoles,holes,hb,show r<17 by omega,show c<17 by omega]

theorem seen_subset (F : Family) (n : Nat) (hn : n≤14) : seen F n ⊆ northwestHoles F := by
  rintro ⟨r,c⟩ h
  obtain ⟨j,hj,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hr,hc,rfl⟩ := (mem_points ..).mp hp
  exact (mem_inside F r j hr (by have := Finset.mem_range.mp hj; omega)).mpr hc

theorem seen_succ (F : Family) (j : Nat) :
    (seen F (j+1)).card=(seen F j).card+(columnRows F j).card := by
  have dj : Disjoint (columnPoints F j) (seen F j) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨r,c⟩ hx hy
    have eq := ((mem_points ..).mp hx).2.2
    obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hy
    have e := ((mem_points ..).mp mem).2.2
    have less := Finset.mem_range.mp hi
    omega
  have cards : (columnPoints F j).card=(columnRows F j).card := by
    apply Finset.card_image_of_injective
    intro r s h
    exact congrArg Prod.fst h
  have unionEq : seen F (j+1)=columnPoints F j ∪ seen F j := by
    ext p
    simp [seen,Finset.range_succ]
  rw [unionEq,Finset.card_union_of_disjoint dj,cards,Nat.add_comm]

noncomputable def state {F : Family} (v : IsPacking 33 F) (c : Nat) : Boundary :=
  pending (aged v 14 c 2) (aged v 14 c 1)

noncomputable abbrev grp {F : Family} (v : IsPacking 33 F) (c : Nat) := actualGroup v 14 c

private theorem advance_eq {F : Family} (v : IsPacking 33 F) (c : Nat) :
    advance (state v c) (grp v c)=state v (c+1) := by
  have a : aged v 14 (c+1) 2=aged v 14 c 1 := by
    by_cases h : 1≤c
    · simp only [aged,if_pos h,if_pos (show 2≤c+1 by omega),show c+1-2=c-1 by omega]
    · simp only [aged,if_neg h,if_neg (show ¬2≤c+1 by omega)]
  have b : aged v 14 (c+1) 1=grp v c := by simp [aged,grp]
  unfold state
  rw [a,b,advance_pending]

private theorem real_occupied {F : Family} (v : IsPacking 33 F) (r c : Nat) (small : r<14) :
    (r,c)∈covered F ↔ r∈(state v c).now∪(grp v c).first := by
  have h := core_ages v 14 c r small
  have z : aged v 14 c 0 = grp v c := by simp [aged,grp]
  simpa only [state,pending,z,Finset.mem_union,or_assoc] using h

private theorem fee_eq {F : Family} (v : IsPacking 33 F) (m c : Nat) :
    cost (Forced14.layout m) (stateWord 14 (state v c)) (sample (digit (grp v c)) 16 0)=
      (columnRows F c).card := by
  rw [show cost (Forced14.layout m) (stateWord 14 (state v c)) (sample (digit (grp v c)) 16 0)=
    cost (freeLayout 14) (stateWord 14 (state v c)) (sample (digit (grp v c)) 16 0) from
    sameCost m 16 0 (state v c) (grp v c),exact_column_cost]
  apply congrArg Finset.card
  ext r
  by_cases hr : r<14
  · simp [columnRows,hr,real_occupied v r c hr]
  · simp [columnRows,hr]

theorem compulsory {F : Family} (v : IsPacking 33 F) (cert : Certificate)
    (bound : (northwestHoles F).card≤2) (k : Fin 8) :
    CornerTransversals.meets (labels (northwestHoles F)) k=true := by
  apply (CornerTransversals.meets_iff ..).mpr
  by_contra bad
  have occupied (j : Nat) (hj : j<14) : ∀ r<16, (mask k j).testBit r=true →
      r∈(state v j).now∪(grp v j).first := by
    intro r hr mark
    obtain ⟨inner,member⟩ := bit_origin k ⟨j,hj⟩ ⟨r,hr⟩ mark
    apply (real_occupied v r j inner).mp
    by_contra uncovered
    have hp := (mem_inside F r j inner hj).mpr uncovered
    apply bad
    refine ⟨16*r+j,member,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    have eq : decode (16*r+j)=(r,j) := by
      apply Prod.ext <;> dsimp [decode] <;> omega
    simpa only [eq] using hp
  have readable (j : Nat) (hj : j≤14) :
      Reads child (root k j (seen F j).card) (stateWord 14 (state v j)) := by
    induction j with
    | zero =>
      have st : state v 0=pending emptyGroup emptyGroup := by simp [state,aged]
      have blank : stateWord 14 (pending emptyGroup emptyGroup)=List.replicate 16 0 := by rfl
      simpa [st,blank,seen] using cert.start k
    | succ j ih =>
      have col : j<14 := by omega
      have sb := Finset.card_le_card (seen_subset F (j+1) hj)
      have budget : (seen F j).card+(columnRows F j).card≤2 := by rw [seen_succ] at sb; omega
      have included := selected_mem (chosen_selection v 14 j)
      have hg : grp v j ∈ groups (tilesAt 14) := by
        simpa only [grp,actualGroup,columnTiles,if_pos (show j+3≤33 by omega)] using included
      have fit := (fits_pending ..).mpr (actual_fit v 14 j)
      have trajectory := actual_forced_path (mask k j) (state v j) (grp v j) hg fit.1 fit.2.1 (occupied j col)
      have result := direct_path child Forced14.dead trajectory (cert.layer k j _ _ col budget)
        (fee_eq v (mask k j) j).symm (ih (by omega))
      simpa only [advance_eq,←seen_succ] using result
  have hl := Finset.card_le_card (seen_subset F 14 (by decide))
  have endWord := readable 14 (by decide)
  have empty := cert.stop k ⟨(seen F 14).card,by omega⟩
  change root k 14 (seen F 14).card=0 at empty
  rw [empty] at endWord
  exact dead_rejects child Forced14.dead _ endWord

theorem original_corner {F : Family} (v : IsPacking 33 F) (cert : Certificate)
    (bound : (northwestHoles F).card≤2) : listed (northwestHoles F) :=
  whole_physical _ bound (compulsory v cert bound)

end CapDP.ForcedCornerPhysical
