import Mathlib
import SeventeenModel
import SeventeenSearch
namespace PentominoSeventeen.Box

theorem gather_bit (f : Nat → Bool) (n j : Nat) :
    (gather f n).testBit j = (decide (j<n) && f j) := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    by_cases below : j<n
    · have extra : j<n+1 := by omega
      have ne : n≠j := by omega
      cases choice : f n <;> simp [gather,ih,below,extra,choice,Nat.testBit_two_pow,ne]
    · by_cases equal : j=n
      · subst j
        cases choice : f n <;> simp [gather,ih,choice,Nat.testBit_two_pow]
      · have large : ¬j<n+1 := by omega
        have ne : n≠j := by omega
        cases choice : f n <;> simp [gather,ih,below,choice,Nat.testBit_two_pow,ne,large]


theorem address {x y a b : Nat} (hx : x < a+2) (hy : y < b+2) :
    (b+2)*x+y < area a b ∧ ((b+2)*x+y)/(b+2)=x ∧ ((b+2)*x+y)%(b+2)=y := by
  have small : (b+2)*x+y < (b+2)*x+(b+2) := Nat.add_lt_add_left hy _
  have large : (x+1)*(b+2) ≤ (a+2)*(b+2) := Nat.mul_le_mul_right _ (by omega)
  have rec : (x+1)*(b+2) = (b+2)*x+(b+2) := by simp [Nat.add_mul,Nat.mul_comm]
  refine ⟨by unfold area; omega,?_,?_⟩
  · rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hy,Nat.zero_add]
  · rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hy]

end PentominoSeventeen.Box

namespace PentominoSeventeen

open Box

structure Selection (a b k full : Nat) where
  chosen : Nat → Prop
  footprint : ∀ j, full.testBit j = true ↔ ∃ q, chosen q ∧ q.testBit j = true
  covers : ∀ p, (required a b k).testBit p = true →
    ∃ q ∈ moves a b k, chosen q ∧ q.testBit p = true
  touches : ∀ q, chosen q → ∃ j, (required a b k).testBit j = true ∧ q.testBit j = true
  separate : ∀ x y, chosen x → chosen y → x ≠ y → ∀ j, x.testBit j = true → y.testBit j = false

theorem bit_bound {m p k : Nat} (bound : m < 2^k) (hit : m.testBit p = true) : p < k := by
  by_contra h
  have e : (m % 2^k).testBit p = false := by simp [Nat.testBit_mod_two_pow,h]
  rw [Nat.mod_eq_of_lt bound,hit] at e
  cases e

end PentominoSeventeen


namespace PentominoSeventeen

noncomputable def familyMask {I : Type} (limit : Nat) (active : I → Prop) (mask : I → Nat) : Nat := by
  classical
  exact Box.gather (fun j => decide (∃ i, active i ∧ (mask i).testBit j = true)) limit

theorem family_bit {I : Type} {limit : Nat} (active : I → Prop) (mask : I → Nat)
    (bounded : ∀ i, active i → mask i < 2^limit) (j : Nat) :
    (familyMask limit active mask).testBit j = true ↔ ∃ i, active i ∧ (mask i).testBit j = true := by
  classical
  by_cases bound : j<limit
  · simp [familyMask,Box.gather_bit,bound]
  · constructor
    · intro hit
      simp [familyMask,Box.gather_bit,bound] at hit
    · rintro ⟨i,member,hit⟩
      exact False.elim (bound (bit_bound (bounded i member) hit))

theorem tagged_disjoint {I : Type} {base : Nat} (active : I → Prop) (mask : I → Nat) (token : Nat → I → Prop)
    (physical : ∀ i k, active i → active k → i ≠ k →
      ∀ j<base, (mask i).testBit j = true → (mask k).testBit j = false)
    (tokenSpec : ∀ j≥base, ∀ i, (mask i).testBit j = true ↔ token j i)
    (unique : ∀ j≥base, ∀ a b, active a → active b → token j a → token j b → a=b) :
    ∀ i k, active i → active k → i ≠ k → ∀ j,
      (mask i).testBit j = true → (mask k).testBit j = false := by
  intro i k hi hk different j hit
  by_cases low : j<base
  · exact physical i k hi hk different j low hit
  · have large : base ≤ j := by omega
    cases other : (mask k).testBit j with
    | false => rfl
    | true =>
      exact False.elim (different (unique j large i k hi hk
        ((tokenSpec j large i).mp hit) ((tokenSpec j large k).mp other)))


noncomputable def family_selection {I : Type} {a b k limit : Nat} (active : I → Prop) (mask : I → Nat)
    (bounded : ∀ i, active i → mask i < 2^limit)
    (legal : ∀ i, active i → mask i ∈ Box.moves a b k)
    (filled : ∀ p, (Box.required a b k).testBit p = true →
      (familyMask limit active mask).testBit p = true)
    (touches : ∀ q ∈ Box.moves a b k, ∃ j, (Box.required a b k).testBit j = true ∧ q.testBit j = true)
    (separates : ∀ i k, active i → active k → i ≠ k →
      ∀ j, (mask i).testBit j = true → (mask k).testBit j = false) :
    Selection a b k (familyMask limit active mask) where
  chosen q := ∃ i, active i ∧ mask i=q
  footprint j := by
    rw [family_bit active mask bounded]
    constructor
    · rintro ⟨i,member,hit⟩
      exact ⟨mask i,⟨i,member,rfl⟩,hit⟩
    · rintro ⟨q,⟨i,member,rfl⟩,hit⟩
      exact ⟨i,member,hit⟩
  covers p need := by
    obtain ⟨i,hi,hit⟩ := (family_bit active mask bounded p).mp (filled p need)
    exact ⟨mask i,legal i hi,⟨i,hi,rfl⟩,hit⟩
  touches q := by
    rintro ⟨i,hi,rfl⟩
    exact touches (mask i) (legal i hi)
  separate x y := by
    rintro ⟨i,hi,rfl⟩ ⟨k,hk,rfl⟩ diff
    exact separates i k hi hk (fun eq => diff (congrArg mask eq))

end PentominoSeventeen

namespace PentominoSeventeen.Local

def optionalID (S : Shape) (k : Fin 4) : Tile S :=
  (⟨S.a-2+k.val/2, by have := S.rows; have := k.isLt; omega⟩,
   ⟨S.b-2+k.val%2, by have := S.columns; omega⟩,1,1)

def optionalSlot {S : Shape} (t : Tile S) : Option (Fin 4) :=
  if t = optionalID S 0 then some 0 else if t = optionalID S 1 then some 1
  else if t = optionalID S 2 then some 2 else if t = optionalID S 3 then some 3 else none

def augment (base : Nat) (tag : Option Nat) := base ||| (tag.map (fun j => 2^j)).getD 0

theorem augment_low {base p boundary : Nat} {tag : Option Nat} (low : p < boundary)
    (bound : ∀ k, tag = some k → boundary ≤ k) :
    (augment base tag).testBit p = base.testBit p := by
  cases tag with
  | none => simp [augment]
  | some k =>
    have hi := bound k rfl
    have diff : k ≠ p := by omega
    simp [augment,Nat.testBit_two_pow,diff]

theorem augment_high {base p boundary : Nat} (tag : Option Nat)
    (limit : base < 2^boundary) (high : boundary ≤ p) :
    (augment base tag).testBit p = true ↔ tag = some p := by
  have empty : base.testBit p = false := by
    cases hit : base.testBit p with
    | false => rfl
    | true => exact False.elim ((Nat.not_lt.mpr high) (bit_bound limit hit))
  cases tag with
  | none => simp [augment,empty]
  | some k => simp [augment,empty,Nat.testBit_two_pow]

def dTile {S : Shape} (t : Tile S) := augment (tileAt t) ((optionalSlot t).map fun k => area S+S.count+k.val)
def dHole (S : Shape) (p : Position S) (k : Fin S.count) := augment (holeAt S p) (some (area S+k.val))
def dSkip (S : Shape) (k : Fin 4) := augment 0 (some (area S+S.count+k.val))

structure Facts (S : Shape) : Prop where
  slots : ∀ t k, optionalSlot t = some k ↔ t = optionalID S k
  tiles : ∀ t : Tile S, dTile t ∈ Box.moves S.a S.b S.count ∧ dTile t < 2^(area S+S.count+4) ∧ tileAt t < 2^(area S)
  holes : ∀ p k, dHole S p k ∈ Box.moves S.a S.b S.count ∧ dHole S p k < 2^(area S+S.count+4) ∧ holeAt S p < 2^(area S)
  skips : ∀ k, dSkip S k ∈ Box.moves S.a S.b S.count ∧ dSkip S k < 2^(area S+S.count+4)
  top : Box.required S.a S.b S.count < 2^(area S+S.count+4)
  required : ∀ p : Fin (area S+S.count+4), (Box.required S.a S.b S.count).testBit p.val =
    decide ((p.val<area S ∧ p.val/(S.b+2)<S.a ∧ p.val%(S.b+2)<S.b) ∨ area S ≤ p.val)
  hits : (Box.moves S.a S.b S.count).all (fun q => (List.range (area S+S.count+4)).any
    (fun p => (Box.required S.a S.b S.count).testBit p && q.testBit p)) = true

inductive Index (S : Shape) where
  | physical (key : Key S)
  | skip (k : Fin 4)

def active {S : Shape} {full : Nat} (D : Data S full) : Index S → Prop
  | .physical p => chosen D.tiles p
  | .skip k => ¬D.tiles (optionalID S k)

def base {S : Shape} {full : Nat} (D : Data S full) : Index S → Nat
  | .physical p => piece D.positions p
  | .skip _ => 0

def tag {S : Shape} : Index S → Option Nat
  | .physical (.inl t) => (optionalSlot t).map fun k => area S+S.count+k.val
  | .physical (.inr h) => some (area S+h.val)
  | .skip k => some (area S+S.count+k.val)

def mask {S : Shape} {full : Nat} (D : Data S full) (i : Index S) := augment (base D i) (tag i)

theorem legal {S : Shape} (facts : Facts S) {full : Nat} (D : Data S full) (i : Index S) :
    mask D i ∈ Box.moves S.a S.b S.count ∧ mask D i < 2^(area S+S.count+4) := by
  cases i with
  | skip k => exact facts.skips k
  | physical p =>
    cases p with
    | inl t => exact ⟨(facts.tiles t).1,(facts.tiles t).2.1⟩
    | inr k => exact ⟨(facts.holes (D.positions k) k).1,(facts.holes (D.positions k) k).2.1⟩

theorem base_bound {S : Shape} (facts : Facts S) {full : Nat} (D : Data S full) (i : Index S) :
    base D i < 2^(area S) := by
  cases i with
  | skip k => exact Nat.two_pow_pos _
  | physical p =>
    cases p with
    | inl t => exact (facts.tiles t).2.2
    | inr k => exact (facts.holes (D.positions k) k).2.2

theorem tag_bound {S : Shape} (i : Index S) (j : Nat) (h : tag i = some j) :
    area S ≤ j ∧ j < area S+S.count+4 := by
  cases i with
  | skip k => simp [tag] at h; have := k.isLt; omega
  | physical p =>
    cases p with
    | inr k => simp [tag] at h; have := k.isLt; omega
    | inl t =>
      cases hslot : optionalSlot t with
      | none => simp [tag,hslot] at h
      | some k =>
        simp [tag,hslot] at h
        have := k.isLt
        omega

theorem low_bit {S : Shape} {full : Nat} (D : Data S full) (i : Index S) {p : Nat} (low : p<area S) :
    (mask D i).testBit p = (base D i).testBit p :=
  augment_low low (fun j h => (tag_bound i j h).1)


noncomputable def optionalOwner {S : Shape} {full : Nat} (D : Data S full) (k : Fin 4) : Index S := by
  classical
  exact if D.tiles (optionalID S k) then .physical (.inl (optionalID S k)) else .skip k

noncomputable def ownerTag {S : Shape} {full : Nat} (D : Data S full) (j : Nat) : Option (Index S) := by
  classical
  exact if h : (area S) ≤ j ∧ j<(area S+S.count) then some (.physical (.inr ⟨j-(area S),by omega⟩))
    else if h : (area S+S.count) ≤ j ∧ j<(area S+S.count+4) then
      let k : Fin 4 := ⟨j-(area S+S.count),by omega⟩
      some (optionalOwner D k)
    else none

theorem owner_hole {S : Shape} {full : Nat} (D : Data S full) (h : Fin S.count) :
    ownerTag D ((area S)+h.val) = some (.physical (.inr h)) := by
  have hi : (area S)+h.val < (area S+S.count) := by have := h.isLt; omega
  simp [ownerTag,hi]

theorem owner_optional {S : Shape} {full : Nat} (D : Data S full) (k : Fin 4) :
    ownerTag D ((area S+S.count)+k.val) =
      some (optionalOwner D k) := by
  classical
  have hi : (area S+S.count)+k.val < (area S+S.count+4) := by have := k.isLt; omega
  have lo : ¬ (area S+S.count)+k.val < (area S+S.count) := by omega
  simp [ownerTag,hi,lo]

theorem owner_of_tag {S : Shape} (facts : Facts S) {full : Nat} (D : Data S full) {a : Index S} {j : Nat}
    (enabled : active D a) (attached : tag a = some j) : ownerTag D j = some a := by
  classical
  cases a with
  | skip k =>
    have eq : (area S+S.count)+k.val=j := Option.some.inj attached
    rw [←eq,owner_optional]
    simp [optionalOwner,show ¬ D.tiles (optionalID S k) from enabled]
  | physical p =>
    cases p with
    | inr h =>
      have eq : (area S)+h.val=j := Option.some.inj attached
      rw [←eq,owner_hole]
    | inl t =>
      cases hs : optionalSlot t with
      | none => simp [tag,hs] at attached
      | some k =>
        have eq : (area S+S.count)+k.val=j := by simpa [tag,hs] using attached
        have tk := (facts.slots t k).mp hs
        subst t
        rw [←eq,owner_optional]
        simp [optionalOwner,show D.tiles (optionalID S k) from enabled]

theorem separate {S : Shape} (facts : Facts S) {full : Nat} (D : Data S full) :
    ∀ a b, active D a → active D b → a ≠ b → ∀ j,
      (mask D a).testBit j = true → (mask D b).testBit j = false := by
  apply tagged_disjoint (active D) (mask D) (fun j a => tag a = some j)
  · intro a b ha hb diff j low hit
    rw [low_bit D a low] at hit
    rw [low_bit D b low]
    cases a with
    | skip _ => simp [base] at hit
    | physical p =>
      cases b with
      | skip _ => simp [base]
      | physical q =>
        exact D.separates p q ha hb (fun eq => diff (congrArg Index.physical eq)) j low hit
  · intro j high i
    exact augment_high (tag i) (base_bound facts D i) high
  · intro j _ a b ha hb ta tb
    exact Option.some.inj ((owner_of_tag facts D ha ta).symm.trans (owner_of_tag facts D hb tb))

noncomputable def foot {S : Shape} {full : Nat} (D : Data S full) := familyMask (area S+S.count+4) (active D) (mask D)

theorem foot_bit {S : Shape} (facts : Facts S) {full : Nat} (D : Data S full) {j : Nat} (low : j<(area S)) :
    (foot D).testBit j = full.testBit j := by
  apply Bool.eq_iff_iff.mpr
  rw [foot,family_bit (active D) (mask D) (fun i _ => (legal facts D i).2),D.represents j low]
  constructor
  · rintro ⟨i,mem,hit⟩
    rw [low_bit D i low] at hit
    cases i with
    | physical p => exact ⟨p,mem,hit⟩
    | skip _ => simp [base] at hit
  · rintro ⟨p,mem,hit⟩
    exact ⟨.physical p,mem,(low_bit D (.physical p) low).trans hit⟩

theorem tag_filled {S : Shape} (facts : Facts S) {full : Nat} (D : Data S full) {j : Nat} (lower : (area S) ≤ j) (upper : j<(area S+S.count+4)) :
    (foot D).testBit j = true := by
  classical
  rw [foot,family_bit (active D) (mask D) (fun i _ => (legal facts D i).2)]
  have lift (i : Index S) (attached : tag i = some j) : (mask D i).testBit j = true :=
    (augment_high (tag i) (base_bound facts D i) lower).mpr attached
  by_cases h : j<(area S+S.count)
  · let k : Fin S.count := ⟨j-(area S),by omega⟩
    refine ⟨.physical (.inr k),True.intro,lift _ ?_⟩
    change some ((area S)+(j-(area S))) = some j
    congr 1
    omega
  · let k : Fin 4 := ⟨j-(area S+S.count),by omega⟩
    have pos : (area S+S.count)+k.val=j := by dsimp [k]; omega
    by_cases tile : D.tiles (optionalID S k)
    · have owns : optionalSlot (optionalID S k) = some k := (facts.slots _ _).mpr rfl
      exact ⟨.physical (.inl (optionalID S k)),tile,lift _ (by simp [tag,owns,pos])⟩
    · exact ⟨.skip k,tile,lift _ (by simp [tag,pos])⟩


theorem covered {S : Shape} (facts : Facts S) {full : Nat} (D : Data S full)
    (core : ∀ p<area S, p/(S.b+2)<S.a → p%(S.b+2)<S.b → full.testBit p = true) :
    ∀ p, (Box.required S.a S.b S.count).testBit p = true → (foot D).testBit p = true := by
  intro p hit
  have bound := bit_bound facts.top hit
  have desc := facts.required ⟨p,bound⟩
  rw [hit] at desc
  obtain ⟨low,x,y⟩ | hi := of_decide_eq_true desc.symm
  · exact (foot_bit facts D low).trans (core p low x y)
  · exact tag_filled facts D hi bound

noncomputable def selection {S : Shape} (facts : Facts S) {full : Nat} (D : Data S full)
    (core : ∀ p<area S, p/(S.b+2)<S.a → p%(S.b+2)<S.b → full.testBit p = true) :
    Selection S.a S.b S.count (foot D) := by
  apply family_selection (active D) (mask D) (fun i _ => (legal facts D i).2)
    (fun i _ => (legal facts D i).1) (covered facts D core) _ (separate facts D)
  intro q member
  obtain ⟨p,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp facts.hits q member)
  exact ⟨p,Bool.and_eq_true_iff.mp h⟩

end PentominoSeventeen.Local
namespace PentominoSeventeen.Edges

theorem gather_ext (f g : Nat → Bool) (k : Nat) (eq : ∀ i<k, f i = g i) :
    Box.gather f k = Box.gather g k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<k
  · simp [Box.gather_bit,hi,eq i hi]
  · simp [Box.gather_bit,hi]

theorem projected {a b m n : Nat} (ha : 0<a) (hb : 0<b)
    (eq : ∀ i<Box.area a b, m.testBit i = n.testBit i) :
    Box.horizontal a b m = Box.horizontal a b n ∧ Box.vertical a b m = Box.vertical a b n := by
  constructor
  · apply gather_ext
    intro p hp
    have div : p/a<2 := (Nat.div_lt_iff_lt_mul ha).mpr hp
    have mod := Nat.mod_lt p ha
    exact eq _ (by simpa only [Nat.add_assoc] using
      (Box.address (a := a) (b := b) (x := p%a) (y := b+p/a) (by omega) (by omega)).1)
  · apply gather_ext
    intro p hp
    have div : p/b<2 := (Nat.div_lt_iff_lt_mul hb).mpr hp
    have mod := Nat.mod_lt p hb
    exact eq _ (Box.address (a := a) (b := b) (x := a+p/b) (y := p%b) (by omega) (by omega)).1

end PentominoSeventeen.Edges
