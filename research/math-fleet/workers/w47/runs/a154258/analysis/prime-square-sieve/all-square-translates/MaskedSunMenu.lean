module
prelude
public import FiniteSunMenu
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section
namespace SunA154258.MaskedMenu
open FiniteUpper

/-- A bit set indexes offsets for which a particular claim has a proof. -/
def Covers (offset : Nat → Nat) (P : Nat → Prop) (bits : Nat) : Prop :=
  ∀ k, bits.testBit k=true → P (offset k)

theorem union {offset : Nat → Nat} {P : Nat → Prop} {a b : Nat}
    (left : Covers offset P a) (right : Covers offset P b) : Covers offset P (a ||| b) := by
  intro k set
  rw [Nat.testBit_or] at set
  rcases Bool.or_eq_true_iff.mp set with l | r
  · exact left k l
  · exact right k r

theorem singleton {offset : Nat → Nat} {P : Nat → Prop} (i : Nat) (valid : P (offset i)) :
    Covers offset P (2^i) := by
  intro k h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  exact h ▸ valid

def Reaches (d h : Nat) : Prop :=
  ∃ s t, 1<s ∧ 1<t ∧ (value s%2=1 ∨ value t%2=1) ∧ value s+(value t)^2=h+d

structure Hit where
  index : Nat
  ordinary : Nat
  squared : Nat

def valid (offset : Nat → Nat) (d : Nat) (h : Hit) : Bool :=
  decide (1<h.ordinary ∧ 1<h.squared ∧
    (value h.ordinary%2=1 ∨ value h.squared%2=1) ∧
    value h.ordinary+(value h.squared)^2=offset h.index+d)

def mask : List Hit → Nat
  | [] => 0
  | h::rest => (2^h.index) ||| mask rest

theorem rows_sound (offset : Nat → Nat) (d : Nat) (hits : List Hit)
    (ok : hits.all (valid offset d)=true) : Covers offset (Reaches d) (mask hits) := by
  induction hits with
  | nil =>
    intro k bit
    simp only [mask,Nat.zero_testBit] at bit
    cases bit
  | cons h rest ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    apply union _ (ih b)
    apply singleton
    exact ⟨h.ordinary,h.squared,of_decide_eq_true a⟩

/-- Resolve Fibonacci values from a previously checked table shared by all displacement masks. -/
def fast (offset fib : Nat → Nat) (limit d : Nat) (h : Hit) : Bool :=
  decide (h.ordinary<limit ∧ h.squared<limit ∧ 1<h.ordinary ∧ 1<h.squared ∧
    (fib h.ordinary%2=1 ∨ fib h.squared%2=1) ∧
    fib h.ordinary+(fib h.squared)^2=offset h.index+d)

theorem fast_rows (offset fib : Nat → Nat) (limit d : Nat) (hits : List Hit)
    (values : ∀ k, k<limit → fib k=value k)
    (ok : hits.all (fast offset fib limit d)=true) : Covers offset (Reaches d) (mask hits) := by
  apply rows_sound
  apply List.all_eq_true.mpr
  intro h mem
  have v := List.all_eq_true.mp ok h mem
  simp only [fast,decide_eq_true_eq] at v
  obtain ⟨is,js,lo,hi,p,e⟩ := v
  rw [values _ is, values _ js] at p e
  exact decide_eq_true ⟨lo,hi,p,e⟩

/-- A prime at one displacement works for every offset certified by its mask. -/
theorem at_root (offset : Nat → Nat) (prime : Nat → Prop) (m d bits : Nat)
    (h : Covers offset (Reaches d) bits) (positive : 0<d) (small : d<m^2)
    (hp : prime (m^2-d)) (odd : (m^2-d)%2=1) :
    Covers offset (FiniteMenu.Below value prime m) bits := by
  intro k valid
  obtain ⟨s,t,hs,ht,par,eq⟩ := h k valid
  exact ⟨m^2-d, s,t, hp,odd,hs,ht,par,by omega,by omega⟩

/-- A lower group of consecutive set bits certifies every offset below its width. -/
theorem prefix_sound {offset : Nat → Nat} {P : Nat → Prop} {bits width : Nat}
    (full : bits &&& (2^width-1) = 2^width-1) (covers : Covers offset P bits)
    (k : Nat) (lt : k<width) : P (offset k) := by
  apply covers
  have val := congrArg (fun x : Nat => x.testBit k) full
  simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true lt, Bool.and_true] using val

#print axioms prefix_sound
#print axioms rows_sound
#print axioms at_root
end SunA154258.MaskedMenu
