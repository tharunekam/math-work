prelude
import Init.Data.Nat.Bitwise.Basic
import PairFlux

namespace Rule30Flux16

def rot (x : Nat) := (2*x)%65536 ||| (x >>> 15)
def green : Nat → Nat
  | 0 => 1
  | u+1 => let x:=green u; x ^^^ (rot x ^^^ rot (rot x))

abbrev Word := Nat → Bool
def add (f g : Word) (t : Nat) := f t ^^ g t
def mul (f g : Word) (t : Nat) := f t && g t
def diff (f : Word) (t : Nat) := f ((t+1)%16) ^^ f (t%16)

def sum (f : Word) : Nat → Bool
  | 0 => false
  | n+1 => sum f n ^^ f n

private theorem mix (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem distr (a b c : Bool) : ((a ^^ b) && c)=((a && c) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem distr' (a b c : Bool) : (a && (b ^^ c))=((a && b) ^^ (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sum_add (f g : Word) (n : Nat) : sum (fun i=>f i ^^ g i) n=(sum f n ^^ sum g n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih]; exact mix _ _ _ _

private theorem roll_step (a b c d : Bool) :
    ((a ^^ (b ^^ c)) ^^ d)=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem roll (f : Word) (n : Nat) :
    sum (fun i=>f (i+1)) n=(sum f n ^^ (f 0 ^^ f n)) := by
  induction n with
  | zero => simp only [sum,Bool.xor_self]
  | succ n ih =>
    simp only [sum,ih]
    exact roll_step _ _ _ _

def base (i b : Nat) := (green (15-i)).testBit b
def coord (a t : Nat) := (t%16+16-a%16)%16
def coeff (a t s : Nat) := base (coord t s) (coord a t)

def mask (a : Nat) (w : Word) (t : Nat) := sum (fun s=>w (s%16) && coeff a t s) 16

theorem linear (a : Nat) (f g : Word) (t : Nat) :
    mask a (add f g) t=(mask a f t ^^ mask a g t) := by
  unfold mask add
  have e (s : Nat) := distr (f (s%16)) (g (s%16)) (coeff a t s)
  rw [funext e,sum_add]


end Rule30Flux16
#print axioms Rule30Flux16.linear
#print axioms Rule30Flux16.roll
