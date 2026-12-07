import Mathlib

/-! Each row stores the possible starts of monochromatic chains with a fixed
last pair. One bitwise inclusion verifies all starts and chain lengths at once. -/
namespace SharpSpanCertificates

abbrev Coloring := Nat → Nat → Nat → Bool
inductive Kind where | fourFour | fiveThree deriving DecidableEq

inductive Path (g : Coloring) (s : Bool) : Nat → Nat → Nat → Nat → Prop where
  | pair {a b : Nat} (hab : a < b) (hb : b < 16) : Path g s 0 a a b
  | grow {k a x y z : Nat} (p : Path g s k a x y) (hyz : y < z) (hz : z < 16)
      (turn : g x y z = s) : Path g s (k+1) a y z

theorem Path.order {g s k a x y} (p : Path g s k a x y) : x < y ∧ a < y ∧ y < 16 := by
  induction p with
  | pair ab hb => exact ⟨ab, ab, hb⟩
  | grow p yz hz turn ih => exact ⟨yz, ih.2.1.trans yz, hz⟩

/-- The length of a path is its extension count plus two. -/
def Ends (g : Coloring) (s : Bool) (k a b : Nat) := ∃ x, Path g s k a x b

def Has (g : Coloring) (n : Nat) (kind : Kind) : Prop :=
  ∃ a b, b-a=n ∧ match kind with
    | .fourFour => Ends g false 2 a b ∧ Ends g true 2 a b
    | .fiveThree => Ends g false 3 a b ∧ Ends g true 1 a b

def Packet (g : Coloring) : Prop :=
  ∀ a b c d, a<b → b<c → c<d → d<16 →
    (g a b c=g a b d ∧ g a b d=g a c d) ∨ (g a b c=g a b d ∧ g a c d=g b c d) ∨
    (g a b d=g a c d ∧ g a c d=g b c d)

def pins (g : Coloring) : Bool :=
  g 6 7 8 && g 7 8 9 && !(g 5 6 7) && !(g 8 9 10) && !(g 2 3 4) &&
  g 11 12 13 && !(g 7 8 10) && g 4 5 6

def falseFive (g : Coloring) : List Nat → Bool
  | [a,b,c,d,e] => decide (a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<16) &&
    !(g a b c || g a b d || g a b e || g a c d || g a c e ||
      g a d e || g b c d || g b c e || g b d e || g c d e)
  | _ => false

def Admissible (g : Coloring) : Prop :=
  Packet g ∧ pins g = true ∧ (∀ a b, ¬ Ends g true 3 a b) ∧
  (∀ a b, ¬ Ends g false 4 a b) ∧ ∃ q, falseFive g q = true

structure Certificate where
  words : Array Nat
  margins : Array Nat
  span : Nat
  kind : Kind
  five : List Nat

def Certificate.word (d : Certificate) (i j : Nat) := d.words.getD (j*(j-1)/2+i) 0
def earlier (w : Nat) := (w >>> 48) % 65536
def Certificate.g (d : Certificate) (a b c : Nat) := (earlier (d.word b c)).testBit a
def subset (a b : Nat) := (a &&& b) == a
def extract (w : Nat) (s : Bool) := if s then w >>> 48 else w % 281474976710656
def Certificate.reach (d : Certificate) (s : Bool) (i j : Nat) :=
  (extract (d.word i j) s <<< 16) ||| 2^i
def Certificate.finish (d : Certificate) (s : Bool) (j : Nat) :=
  (extract (d.margins.getD j 0) s <<< 16) ||| (2^j-1)

def packetMasks (d : Certificate) (a b c : Nat) : Bool :=
  let x := earlier (d.word a b)
  let y := earlier (d.word a c)
  let z := (earlier (d.word b c)) % 2^a
  if d.g a b c then subset x y && subset y z else subset z y && subset y x

def stepOK (d : Certificate) (a b c : Nat) : Bool :=
  let s := d.g a b c
  packetMasks d a b c && subset (d.reach s a b <<< 16) (d.reach s b c)

def Excludes (d : Certificate) (a b : Nat) : Prop :=
  (d.finish true b).testBit (48+a) = false ∧
  (d.finish false b).testBit (64+a) = false ∧
  ((d.finish false b).testBit (32+a) = true → (d.finish true b).testBit (32+a) = true →
    b-a = d.span ∧ d.kind = .fourFour) ∧
  ((d.finish false b).testBit (48+a) = true → (d.finish true b).testBit (16+a) = true →
    b-a = d.span ∧ d.kind = .fiveThree)

instance (d : Certificate) (a b : Nat) : Decidable (Excludes d a b) := by
  unfold Excludes
  infer_instance

def Row (d : Certificate) (b c : Nat) : Prop :=
  subset (d.reach false b c) (d.finish false c) = true ∧
  subset (d.reach true b c) (d.finish true c) = true ∧ Excludes d b c ∧
  ((List.range b).all fun a => stepOK d a b c) = true

instance (d : Certificate) (b c : Nat) : Decidable (Row d b c) := by
  unfold Row
  infer_instance

def audit (d : Certificate) : Bool :=
  (List.range 16).all fun c => (List.range c).all fun b => decide (Row d b c)

theorem row_of_audit {d b c} (ok : audit d = true) (bc : b<c) (hc : c<16) : Row d b c :=
  of_decide_eq_true <| List.all_eq_true.mp
    (List.all_eq_true.mp ok c (List.mem_range.mpr hc)) b (List.mem_range.mpr bc)

theorem step_of_audit {d a b c} (ok : audit d = true) (ab : a<b) (bc : b<c) (hc : c<16) :
    stepOK d a b c = true :=
  List.all_eq_true.mp (row_of_audit ok bc hc).2.2.2 a (List.mem_range.mpr ab)

theorem bit_subset {a b i : Nat} (h : subset a b = true)
    (bit : a.testBit i = true) : b.testBit i = true := by
  have e : a &&& b = a := by simpa [subset] using h
  have r := congrArg (fun n : Nat => n.testBit i) e
  simpa [Nat.testBit_and, bit] using r

theorem mask_packet {x y z w : Bool}
    (h : if w then (x=true → y=true) ∧ (y=true → z=true)
         else (z=true → y=true) ∧ (y=true → x=true)) :
    (x=y ∧ y=z) ∨ (x=y ∧ z=w) ∨ (y=z ∧ z=w) := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all

theorem packet_of_audit {d} (ok : audit d = true) : Packet d.g := by
  intro a b c t ab bc ct ht
  have pk := (Bool.and_eq_true_iff.mp (step_of_audit ok bc ct ht)).1
  have e : ((earlier (d.word c t)) % 2^b).testBit a = d.g a c t := by
    simp [Nat.testBit_mod_two_pow, ab, Certificate.g]
  apply mask_packet
  cases h : d.g b c t with
  | false =>
    simp [packetMasks, h] at pk
    constructor
    · intro hz
      exact bit_subset pk.1 (e.trans hz)
    · intro hy
      exact bit_subset pk.2 hy
  | true =>
    simp [packetMasks, h] at pk
    constructor
    · intro hx
      exact bit_subset pk.1 hx
    · intro hy
      exact e.symm.trans (bit_subset pk.2 hy)

theorem reach_sound {d s k a x y} (ok : audit d = true) (path : Path d.g s k a x y) :
    (d.reach s x y).testBit (16*k+a) = true := by
  induction path with
  | pair hab hb => simp [Certificate.reach]
  | @grow k a x y z p yz hz hcol ih =>
    have trans := (Bool.and_eq_true_iff.mp (step_of_audit ok p.order.1 yz hz)).2
    change subset (d.reach (d.g x y z) x y <<< 16) (d.reach (d.g x y z) y z) = true at trans
    rw [hcol] at trans
    apply bit_subset trans
    rw [Nat.testBit_shiftLeft]
    simp [show 16 ≤ 16*(k+1)+a by omega, show 16*(k+1)+a-16=16*k+a by omega, ih]

theorem finish_sound {d s k a b} (ok : audit d = true) (h : Ends d.g s k a b) :
    (d.finish s b).testBit (16*k+a) = true := by
  obtain ⟨x, p⟩ := h
  have r := row_of_audit ok p.order.1 p.order.2.2
  cases s with
  | false => exact bit_subset r.1 (reach_sound ok p)
  | true => exact bit_subset r.2.1 (reach_sound ok p)

theorem bounds_of_audit {d} (ok : audit d = true) :
    (∀ a b, ¬ Ends d.g true 3 a b) ∧ (∀ a b, ¬ Ends d.g false 4 a b) ∧
    (∀ n k, Has d.g n k → n=d.span ∧ k=d.kind) := by
  constructor
  · rintro a b ⟨x,p⟩
    have h := (row_of_audit ok p.order.2.1 p.order.2.2).2.2.1.1
    have f := finish_sound ok (show Ends d.g true 3 a b from ⟨x,p⟩)
    rw [h] at f
    contradiction
  constructor
  · rintro a b ⟨x,p⟩
    have h := (row_of_audit ok p.order.2.1 p.order.2.2).2.2.1.2.1
    have f := finish_sound ok (show Ends d.g false 4 a b from ⟨x,p⟩)
    rw [h] at f
    contradiction
  · intro n k h
    obtain ⟨a,b,hn,hw⟩ := h
    cases k with
    | fourFour =>
      obtain ⟨hf,ht⟩ := hw
      obtain ⟨x,p⟩ := hf
      have ex := (row_of_audit ok p.order.2.1 p.order.2.2).2.2.1.2.2.1
      have both := ex (finish_sound ok (show Ends d.g false 2 a b from ⟨x,p⟩)) (finish_sound ok ht)
      exact ⟨hn.symm.trans both.1, both.2.symm⟩
    | fiveThree =>
      obtain ⟨hf,ht⟩ := hw
      obtain ⟨x,p⟩ := hf
      have ex := (row_of_audit ok p.order.2.1 p.order.2.2).2.2.1.2.2.2
      have both := ex (finish_sound ok (show Ends d.g false 3 a b from ⟨x,p⟩)) (finish_sound ok ht)
      exact ⟨hn.symm.trans both.1, both.2.symm⟩

end SharpSpanCertificates
