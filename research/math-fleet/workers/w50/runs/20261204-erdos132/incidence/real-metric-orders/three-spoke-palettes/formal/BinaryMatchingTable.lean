import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.IntervalCases

namespace Erdos132.BinaryMatching
inductive Model | two | three | angular | pentagon deriving DecidableEq, Repr
abbrev N := ℚ × ℚ
abbrev P := N × N
abbrev Mask := Fin 6→Bool
abbrev Bits := Fin 3→Bool

def rad : Model→ℚ | .two | .three => 2 | .angular => 3 | .pentagon => 5
def num (z : ℚ) : N := (z,0)
def ratio : Model→N | .two => num 2 | .three => num 3 | .angular => (2,1) | .pentagon => (3/2,1/2)
def plus (a b : N) : N := (a.1+b.1,a.2+b.2)
def minus (a b : N) : N := (a.1-b.1,a.2-b.2)
def times (m : Model) (a b : N) : N := (a.1*b.1+rad m*a.2*b.2,a.1*b.2+a.2*b.1)
def norm (m : Model) (a : N) : ℚ := a.1^2-rad m*a.2^2
def divN (m : Model) (a b : N) : N :=
  times m a (b.1/norm m b,-b.2/norm m b)
def agree (m : Model) (a b : N) : Bool := decide (norm m (minus a b)=0)
def pall (a b : P) : P := (plus a.1 b.1,plus a.2 b.2)
def psub (a b : P) : P := (minus a.1 b.1,minus a.2 b.2)
def scale (m : Model) (q : N) (p : P) : P := (times m q p.1,times m q p.2)

def zpt : P := (num 0,num 0)
def e₁ : P := (num 1,num 0)
def e₂ : P := (num 0,num 1)
def tag (m : Model) (b : Bool) := if b then ratio m else num 1

def edge (i j : Fin 4) : Fin 6 :=
  (![![0,0,1,2],![0,0,3,4],![1,3,0,5],![2,4,5,0]] : Fin 4→Fin 4→Fin 6) i j
def side (m : Model) (g : Mask) (i j : Fin 4) : N :=
  if i=j then num 0 else tag m (g (edge i j))
def others (k : Fin 4) : Fin 3→Fin 4 :=
  (![![1,2,3],![0,2,3],![0,1,3],![0,1,2]] : Fin 4→Fin 3→Fin 4) k

def gg (r s h : N) := minus (plus r s) h
def den (m : Model) (r s h : N) := minus (times m (num 4) (times m r s)) (times m (gg r s h) (gg r s h))
def coordinate (m : Model) (a b c : P) (r s h x y z : N) : P :=
  let g := gg r s h
  let u := minus (plus r x) y
  let v := minus (plus s x) z
  let D := den m r s h
  let A := divN m (minus (times m (num 2) (times m s u)) (times m g v)) D
  let B := divN m (minus (times m (num 2) (times m r v)) (times m g u)) D
  pall a (pall (scale m A (psub b a)) (scale m B (psub c a)))

def pin (m : Model) (g : Mask) : Fin 4→P :=
  ![zpt,e₁,e₂,coordinate m zpt e₁ e₂ (side m g 0 1) (side m g 0 2) (side m g 1 2)
    (side m g 0 3) (side m g 1 3) (side m g 2 3)]
def distN (m : Model) (g : Mask) (p q : P) : N :=
  let x := minus p.1 q.1
  let y := minus p.2 q.2
  let r := side m g 0 1
  let s := side m g 0 2
  plus (plus (times m r (times m x x)) (times m (gg r s (side m g 1 2)) (times m x y)))
    (times m s (times m y y))
def mate (m : Model) (g : Mask) (k : Fin 4) (w : Bits) : P :=
  let a := others k 0
  let b := others k 1
  let c := others k 2
  coordinate m (pin m g a) (pin m g b) (pin m g c)
    (side m g a b) (side m g a c) (side m g b c)
    (tag m (w 0)) (tag m (w 1)) (tag m (w 2))
def pinOK (m : Model) (g : Mask) : Bool :=
  (List.finRange 3).all (fun k=>agree m (distN m g (pin m g 3) (pin m g k.castSucc)) (side m g 3 k.castSucc))
def usable (m : Model) (g : Mask) (k : Fin 4) (w : Bits) : Bool :=
  let x := mate m g k w
  (List.finRange 3).all (fun j=>agree m (distN m g (pin m g (others k j)) x) (tag m (w j))) &&
    (List.finRange 4).all (fun j=>decide (x≠pin m g j))

def compatible (m : Model) (g : Mask) (i j : Fin 4) (u v : Bits) : Bool :=
  let x := mate m g i u
  let y := mate m g j v
  let d := distN m g x y
  let s := distN m g x (pin m g i)
  let t := distN m g y (pin m g j)
  (agree m d (num 1) || agree m d (ratio m)) &&
    (agree m s t || agree m (times m (num 3) s) t || agree m s (times m (num 3) t))

def intBits (i : Fin 8) : Bits :=
  fun j=>decide ((i.val/2^j.val)%2=1)
def codes : List Bits := (List.finRange 8).map intBits
def candidates (m : Model) (g : Mask) (i : Fin 4) := codes.filter (usable m g i)
def block (m : Model) (g : Mask) : Bool := !(pinOK m g) ||
  (candidates m g 0).all (fun a=>(candidates m g 1).all (fun b=>
    !(compatible m g 0 1 a b) || (candidates m g 2).all (fun c=>
      !(compatible m g 0 2 a c && compatible m g 1 2 b c) ||
        (candidates m g 3).all (fun d=>!(compatible m g 0 3 a d && compatible m g 1 3 b d &&
          compatible m g 2 3 c d)))))

theorem codes_all : ∀ w : Bits,w∈codes := by decide
theorem others_ne : ∀i : Fin 4,∀j : Fin 3,others i j≠i := by decide
theorem others_inj : ∀i : Fin 4,Function.Injective (others i) := by decide
theorem denominators : ∀m : Model,∀i j k : Bool,norm m (den m (tag m i) (tag m j) (tag m k))≠0 := by
  intro m
  cases m <;> decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem complete (m : Model) : ∀g : Mask,block m g=true := by
  cases m <;> decide

#print axioms complete
#print axioms denominators
end Erdos132.BinaryMatching
