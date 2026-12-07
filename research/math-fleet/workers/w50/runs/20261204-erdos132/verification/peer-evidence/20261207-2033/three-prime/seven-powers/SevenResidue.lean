import Init

namespace Erdos132.SevenResidue

abbrev Word := Nat
abbrev R := Word × Word

def ones : Word := 0x1111111
def top : Word := 0x8888888
def mask : Word := 0xfffffff

def reduce (s : Word) : Word :=
  s - 7 * (((s + ones) &&& top) >>> 3)

def plus (a b : Word) : Word := reduce (a + b)
def neg (a : Word) : Word := reduce (0x7777777 - a)
def roll (u : Word) : Word := ((u <<< 4) &&& mask) ||| (u >>> 24)
def digit (u n : Nat) : Nat := (u >>> (4*n)) &&& 15

def reflect (u : Word) : Word :=
  digit u 0 ||| (digit u 6 <<< 4) ||| (digit u 5 <<< 8) ||| (digit u 4 <<< 12) |||
  (digit u 3 <<< 16) ||| (digit u 2 <<< 20) ||| (digit u 1 <<< 24)

def scale (u n : Nat) : Word :=
  let t := plus u u
  let v := plus t t
  plus (if (n &&& 1) = 1 then u else 0)
    (plus (if (n &&& 2) = 2 then t else 0) (if (n &&& 4) = 4 then v else 0))

def mulLoop : Nat → Word → Word → Word → Word
  | 0, _, _, acc => acc
  | k+1, a, b, acc => mulLoop k (roll a) (b >>> 4) (plus acc (scale a (b &&& 15)))

def times (a b : Word) : Word := mulLoop 7 a b 0
def sub (u v : R) : R := (plus u.1 (neg v.1), plus u.2 (neg v.2))
def bar (v : R) : R := (reflect v.1, neg (reflect v.2))
def mul (u v : R) : R :=
  (plus (times u.1 v.1) (neg (times u.2 v.2)), plus (times u.1 v.2) (times u.2 v.1))

def quarter (u : R) : R := (neg u.2,u.1)
def quarters (u v : R) : Bool :=
  let t := quarter u
  let w := quarter t
  u == v || t == v || w == v || quarter w == v

def orbit : Nat → R → R → Bool
  | 0, _, _ => false
  | k+1, u, v => quarters u v || orbit k (roll u.1,roll u.2) v

def pure (v : R) : Bool := orbit 7 (bar v) v

def root (h t : Nat) : R :=
  let x := 1 <<< (4*t)
  match h with
  | 0 => (x,0)
  | 1 => (0,x)
  | 2 => (neg x,0)
  | _ => (0,neg x)

def differencesAux : List R → List R → List R
  | [], _ => []
  | x::xs, seen => seen.map (sub x) ++ differencesAux xs (seen ++ [x])

def differences (points : List R) : List R := differencesAux points []

def fit : List R → Option R → Bool
  | [], _ => true
  | v::vs, w =>
      if pure v then fit vs w
      else match w with
      | none => fit vs (some v)
      | some u => pure (mul u (bar v)) && fit vs w

def compatible (points : List R) : Bool := fit (differences points) none

structure Tip where
  digit : Nat
  value : R

def tips (S : List R) (h : Nat) (u : R) : List Tip :=
  ((List.range 4).flatMap fun e =>
    if e = h then [] else (List.range 7).map fun t =>
      (⟨t, sub u (root e t)⟩ : Tip)).filter fun y => compatible (S ++ [y.value])

def rejects (B C b c : Nat) : Bool :=
  let u := root 0 0
  let v := root B b
  let w := root C c
  let S := [(0,0),u,v,w]
  let Y := tips S 0 u
  let Z := tips S B v
  let W := tips S C w
  Y.all fun y => Z.all fun z =>
    let pair := S ++ [y.value,z.value]
    !(compatible pair) || W.all fun t =>
      (b == 0 && c == 0 && y.digit == 0 && z.digit == 0 && t.digit == 0) ||
        !(compatible (pair ++ [t.value]))

end Erdos132.SevenResidue
