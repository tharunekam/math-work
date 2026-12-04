import GeometryTransfer
import BitTransfer

/-! The exact one-anchor-column row language and its nine-state determinization. -/
namespace CapDP.RowMachine
open CapDP.GeometryTransfer CapDP.BitTransfer

abbrev S := Fin 64
abbrev Digit := Fin 8
abbrev Tag := Fin 9
abbrev RowInput := Bool × Digit

def rows (n : Nat) : Rows := (Finset.range 3).filter (fun r => n.testBit r = true)
def boundary (s : S) : Boundary := ⟨rows (s.val%8),rows (s.val/8)⟩

def shapes (flush : Bool) : List Bits :=
  if flush then [⟨0,0,0⟩] else [⟨0,0,0⟩,⟨7,1,1⟩,⟨7,4,4⟩,⟨1,1,7⟩,⟨4,4,7⟩]

def physicalColumn (e : RowInput) : Column :=
  ⟨if e.1 then [] else tilesAt 1, rows e.2.val⟩

def edgeTarget (s : S) (g : Bits) : S :=
  ⟨(((s.val/8) ||| g.y) + 8*g.z)%64,Nat.mod_lt _ (by decide)⟩

def nfaStep (e : RowInput) (s : S) : Finset S :=
  (((shapes e.1).filter (fun g => decide (
    ((s.val%8) &&& g.x)=0 ∧ ((s.val/8) &&& g.y)=0 ∧ ((s.val%8) ||| g.x)=e.2.val))).map
     (edgeTarget s)).toFinset

def physicalNext (e : RowInput) (s : Boundary) : Finset Boundary :=
  ((groups (physicalColumn e).pool).filter (Fits (Finset.range 3) (physicalColumn e).required s)).image
    (advance s)

/-- Only five possibilities at one anchor row: the empty choice and the
four actual V pentominoes. This checks the three occupied lanes for every choice. -/
theorem single_row_groups :
    (groups (tilesAt 1)).image pack = (shapes false).toFinset := by decide

theorem edge_target_no_wrap : ∀ (s : S), ∀ g ∈ shapes false,
    ((s.val/8) ||| g.y) + 8*g.z < 64 := by decide

private def rawCarry (s : S) : Carry := ⟨s.val%8,s.val/8⟩

private theorem encode_digit (d : Digit) : encode (rows d.val) = d.val := by
  have h : ∀ k : Digit, encode (rows k.val) = k.val := by decide
  exact h d

private theorem packed_boundary (s : S) : packState (boundary s) = rawCarry s := by
  have lo : s.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have hi : s.val / 8 < 8 := by have hs := s.isLt; omega
  change Carry.mk (encode (rows (s.val%8))) (encode (rows (s.val/8))) = _
  exact congrArg₂ Carry.mk (encode_digit ⟨_,lo⟩) (encode_digit ⟨_,hi⟩)

private theorem packState_inj : Function.Injective packState := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have ac : a = c := encode_injective (congrArg Carry.x he)
  have bd : b = d := encode_injective (congrArg Carry.y he)
  cases ac
  cases bd
  rfl

private abbrev rowOK (s : S) (w : Digit) (b : Bits) : Prop :=
  ((s.val%8) &&& b.x)=0 ∧ ((s.val/8) &&& b.y)=0 ∧ ((s.val%8) ||| b.x)=w.val

private theorem shape_image (e : RowInput) :
    (groups (physicalColumn e).pool).image pack = (shapes e.1).toFinset := by
  rcases e with ⟨f,w⟩
  cases f
  · exact single_row_groups
  · change (groups []).image pack = (shapes true).toFinset
    decide

private theorem row_mask_check : ∀ (f : Bool) (s : S), ∀ b ∈ shapes f,
    (((s.val%8) ||| b.x) &&& 7) = ((s.val%8) ||| b.x) := by decide

private theorem edge_unpack : ∀ (f : Bool) (s : S), ∀ b ∈ shapes f,
    rawCarry (edgeTarget s b) = takeStep (rawCarry s) b := by decide

private theorem fit_refines (e : RowInput) (s : S) (g : CG)
    (hb : pack g ∈ shapes e.1) :
    rowOK s e.2 (pack g) ↔ Fits (Finset.range 3) (physicalColumn e).required (boundary s) g := by
  have cond : rowOK s e.2 (pack g) ↔ Okay 3 e.2.val (rawCarry s) (pack g) := by
    change (_ ∧ _ ∧ ((s.val%8) ||| (pack g).x) = e.2.val) ↔
      (_ ∧ _ ∧ (((s.val%8) ||| (pack g).x) &&& 7) = e.2.val)
    rw [row_mask_check e.1 s _ hb]
    rfl
  apply cond.trans
  have geo := okay_iff_fits 3 (rows e.2.val) (boundary s) g
  rw [encode_digit,packed_boundary] at geo
  exact geo

private theorem target_refines (e : RowInput) (s : S) (g : CG)
    (hb : pack g ∈ shapes e.1) :
    boundary (edgeTarget s (pack g)) = advance (boundary s) g := by
  apply packState_inj
  rw [packed_boundary,edge_unpack e.1 s _ hb,←packed_boundary s,takeStep_refines]

private theorem mem_step (e : RowInput) (s t : S) :
    t ∈ nfaStep e s ↔ ∃ b ∈ shapes e.1, rowOK s e.2 b ∧ edgeTarget s b = t := by
  constructor
  · intro h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨member,ok⟩ := List.mem_filter.mp hb
    exact ⟨b,member,of_decide_eq_true ok,eq⟩
  · rintro ⟨b,hb,ok,eq⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true ok⟩,eq⟩)

/-- The packed row test and next carry agree with each physical group.
The bounded arithmetic checks inspect only three-bit lanes. -/
theorem edge_refines (e : RowInput) (s : S) :
    (nfaStep e s).image boundary = physicalNext e (boundary s) := by
  ext dest
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨b,hb,ok,rfl⟩ := (mem_step e s t).mp ht
    have him : b ∈ (groups (physicalColumn e).pool).image pack := by
      rw [shape_image]
      exact List.mem_toFinset.mpr hb
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp him
    exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr
      ⟨hg,(fit_refines e s g hb).mp ok⟩,(target_refines e s g hb).symm⟩
  · intro h
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨member,fit⟩ := Finset.mem_filter.mp hg
    have him : pack g ∈ (groups (physicalColumn e).pool).image pack :=
      Finset.mem_image.mpr ⟨g,member,rfl⟩
    rw [shape_image] at him
    have hb := List.mem_toFinset.mp him
    exact Finset.mem_image.mpr ⟨edgeTarget s (pack g),(mem_step e s _).mpr
      ⟨pack g,hb,(fit_refines e s g hb).mpr fit,rfl⟩,target_refines e s g hb⟩

theorem boundary_inj : Function.Injective boundary := by
  have finite_check : ∀ a b : S, boundary a = boundary b → a=b := by decide
  exact fun _ _ h => finite_check _ _ h

def members (sig : Nat) : Finset S := Finset.univ.filter (fun s => sig.testBit s.val)
def signature (ss : Finset S) : Nat := encode (ss.image Fin.val)

theorem signature_bit (ss : Finset S) (s : S) : (signature ss).testBit s.val = true ↔ s ∈ ss := by
  rw [signature,bit_encode]
  constructor
  · rintro h
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
    exact (Fin.ext eq) ▸ hu
  · intro hs
    exact Finset.mem_image.mpr ⟨s,hs,rfl⟩

theorem in_members (sig : Nat) (s : S) : s ∈ members sig ↔ sig.testBit s.val = true := by
  simp [members]

def move (e : RowInput) (sig : Nat) : Nat := signature ((members sig).biUnion (nfaStep e))

theorem move_bit (e : RowInput) (sig : Nat) (t : S) :
    (move e sig).testBit t.val = true ↔ ∃ s ∈ members sig, t ∈ nfaStep e s := by
  rw [move,signature_bit,Finset.mem_biUnion]

def code (t : Tag) : Nat :=
  (#[0,1,2,16,128,68719477248,144115188075855872,1152921504606846976,2305843009213693952] :
    Array Nat)[t.val]!

def ordinary : Array (Array Tag) :=
  #[#[0,0,0,0,0,0,0,0],
    #[1,6,0,0,7,0,0,5],
    #[0,1,0,0,0,7,0,0],
    #[0,0,0,0,1,6,0,0],
    #[0,0,0,0,0,0,0,1],
    #[0,2,0,0,3,8,0,0],
    #[0,4,0,0,0,0,0,0],
    #[0,0,0,0,4,0,0,0],
    #[0,0,0,0,0,4,0,0]]
def tail : Array (Array Tag) :=
  #[#[0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0],
    #[0,0,0,0,1,0,0,0],
    #[0,0,0,0,0,0,0,1],
    #[0,2,0,0,3,0,0,0],
    #[0,4,0,0,0,0,0,0],
    #[0,0,0,0,4,0,0,0],
    #[0,0,0,0,0,4,0,0]]

def fastStep (e : RowInput) (t : Tag) : Tag :=
  ((if e.1 then tail else ordinary)[t.val]!)[e.2.val]!

/-- The 144 entries include the dead state and both zero-row flushes. -/
theorem table_correct (e : RowInput) (t : Tag) : code (fastStep e t) = move e (code t) := by
  have finite_check : ∀ (flush : Bool) (letter : Digit) (q : Tag),
      code (fastStep (flush,letter) q) = move (flush,letter) (code q) := by decide
  exact finite_check e.1 e.2 t

def run : List RowInput → Tag → Tag
  | [], t => t
  | e::es, t => run es (fastStep e t)

def walk : List RowInput → S → S → Prop
  | [], s, t => s=t
  | e::es, s, t => ∃ u ∈ nfaStep e s, walk es u t

theorem run_bit (es : List RowInput) (tag : Tag) (t : S) :
    (code (run es tag)).testBit t.val = true ↔ ∃ s ∈ members (code tag), walk es s t := by
  induction es generalizing tag with
  | nil =>
    change _ ↔ ∃ s ∈ members (code tag), s=t
    rw [←in_members]
    constructor
    · intro ht
      exact ⟨t,ht,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact hs
  | cons e es ih =>
    rw [run,ih]
    constructor
    · rintro ⟨u,hu,more⟩
      rw [in_members,table_correct,move_bit] at hu
      obtain ⟨s,hs,hmove⟩ := hu
      exact ⟨s,hs,u,hmove,more⟩
    · rintro ⟨s,hs,u,hu,more⟩
      refine ⟨u,?_,more⟩
      rw [in_members,table_correct,move_bit]
      exact ⟨s,hs,hu⟩

def physicalWalk : List RowInput → Boundary → Boundary → Prop
  | [], s, t => s=t
  | e::es, s, t => ∃ u ∈ physicalNext e s, physicalWalk es u t

theorem walk_iff_physical (es : List RowInput) (s t : S) :
    walk es s t ↔ physicalWalk es (boundary s) (boundary t) := by
  induction es generalizing s with
  | nil => exact ⟨congrArg boundary,fun h => boundary_inj h⟩
  | cons e es ih =>
    constructor
    · rintro ⟨u,hmove,more⟩
      refine ⟨boundary u,?_,(ih _).mp more⟩
      rw [←edge_refines]
      exact Finset.mem_image.mpr ⟨u,hmove,rfl⟩
    · rintro ⟨u,hm,more⟩
      rw [←edge_refines] at hm
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
      exact ⟨v,hv,(ih _).mpr more⟩

theorem physicalWalk_iff_evaluate (es : List RowInput) (s t : Boundary) :
    physicalWalk es s t ↔ ∃ out, (t,out) ∈ evaluate (Finset.range 3) (es.map physicalColumn) s := by
  induction es generalizing s with
  | nil =>
    constructor
    · intro h
      change s = t at h
      subst t
      exact ⟨[],Finset.mem_singleton_self _⟩
    · rintro ⟨out,h⟩
      have eq : (t,out) = (s,[]) := Finset.mem_singleton.mp h
      exact (congrArg Prod.fst eq).symm
  | cons e es ih =>
    constructor
    · rintro ⟨u,hu,more⟩
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨out,hout⟩ := (ih _).mp more
      exact ⟨_,Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_image.mpr ⟨(t,out),hout,rfl⟩⟩⟩
    · rintro ⟨out,hout⟩
      obtain ⟨g,hg,hout⟩ := Finset.mem_biUnion.mp hout
      obtain ⟨⟨stop,tailOut⟩,ht,eq⟩ := Finset.mem_image.mp hout
      have st : stop=t := congrArg Prod.fst eq
      subst stop
      exact ⟨_,Finset.mem_image.mpr ⟨g,hg,rfl⟩,(ih _).mpr ⟨tailOut,ht⟩⟩

def accept (es : List RowInput) : Bool := (code (run es 1)).testBit 0

theorem accept_iff_geometric_path (es : List RowInput) :
    accept es = true ↔ ∃ out, (boundary 0,out) ∈
      evaluate (Finset.range 3) (es.map physicalColumn) (boundary 0) := by
  have initial : members (code 1) = {0} := by decide
  change (code (run es 1)).testBit (0 : S).val = true ↔ _
  rw [run_bit,initial]
  constructor
  · rintro ⟨s,hs,hwalk⟩
    have hs' : s=0 := Finset.mem_singleton.mp hs
    subst s
    exact (physicalWalk_iff_evaluate ..).mp ((walk_iff_physical ..).mp hwalk)
  · intro h
    exact ⟨0,Finset.mem_singleton_self _,
      (walk_iff_physical ..).mpr ((physicalWalk_iff_evaluate ..).mpr h)⟩

end CapDP.RowMachine
