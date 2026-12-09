import Init
import Init.Data.List.Sort

namespace WilsonPrefixKernel

def clearPower (p : Nat) : Nat → Nat → Nat
  | 0,r => r
  | fuel+1,r => if r == 0 || r % p != 0 then r else clearPower p fuel (r/p)

/-- After processing every smaller prime, a residual with k distinct factors
is at least p^k. The Boolean returns false on exhaustion or a possible hit. -/
def rejectRemaining : List Nat → Nat → Nat → Bool
  | _,0,_ => false
  | [],_+1,_ => false
  | p::ps,k+1,r =>
    if r<p^(k+1) then true
    else if r%p=0 then
      let reduced := clearPower p 160 r
      reduced % p != 0 && rejectRemaining ps k reduced
    else rejectRemaining ps (k+1) r

def sums (d : Nat) : List Nat → List Nat
  | [] => [0]
  | x::xs =>
    let previous := sums d xs
    previous ++ previous.map (fun y => (x+y)%d)

inductive Box where
  | empty
  | leaf (y : Nat)
  | node (a b : Nat) (l r : Box)
deriving Inhabited

def low : Box → Nat
  | .empty => 0
  | .leaf x => x
  | .node a _ _ _ => a

def high : Box → Nat
  | .empty => 0
  | .leaf x => x
  | .node _ b _ _ => b

def join (l r : Box) : Box :=
  match l,r with
  | .empty,t | t,.empty => t
  | _,_ => .node (min (low l) (low r)) (max (high l) (high r)) l r

def base : List Nat → Box
  | [] => .empty
  | x::xs => join (.leaf x) (base xs)

def build : Nat → List Nat → Box
  | 0,xs => base xs
  | d+1,xs => if xs.length<2 then base xs else
    let k := xs.length/2
    join (build d (xs.take k)) (build d (xs.drop k))

def probe (x lo hi shift : Nat) (f : Nat → Bool) : Box → Bool
  | .empty => true
  | .leaf y =>
    let s := x+y
    if lo≤s && s≤hi then f (s-shift) else true
  | .node a b l r =>
    if x+b<lo || hi<x+a then true else probe x lo hi shift f l && probe x lo hi shift f r

/-- A fuel-bounded merge whose entire recursion is available to the kernel. -/
def mergeFuel : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeFuel fuel xs (y :: ys)
    else y :: mergeFuel fuel (x :: xs) ys

/-- The inputs contain at most 2048 entries, so depth 16 reaches singleton lists. -/
def sortFuel : Nat → List Nat → List Nat
  | 0, xs => xs
  | fuel + 1, xs =>
    if xs.length < 2 then xs
    else
      let middle := xs.length / 2
      mergeFuel xs.length (sortFuel fuel (xs.take middle))
        (sortFuel fuel (xs.drop middle))

def checkWith (f : Nat → Bool) (lower upper modulus : Nat) (left right : List Nat) : Bool :=
  let ys := sortFuel 16 (sums modulus right)
  let tree := build 16 ys
  (sums modulus left).all (fun x => probe x lower upper 0 f tree &&
    probe x (modulus+lower) (modulus+upper) modulus f tree)

def check (k lower upper modulus : Nat) (left right primes : List Nat) : Bool :=
  checkWith (fun m => rejectRemaining primes k (m*(m+1))) lower upper modulus left right

def rejectExactPrefix (omitted trial : List Nat) (k m : Nat) : Bool :=
  omitted.any (fun p => decide (p ∣ m*(m+1))) || rejectRemaining trial k (m*(m+1))

def checkExactPrefix (k lower upper modulus : Nat)
    (left right omitted trial : List Nat) : Bool :=
  checkWith (rejectExactPrefix omitted trial k) lower upper modulus left right

end WilsonPrefixKernel
#print "W9061635_GENERIC_AUDIT_25fb8ba4a45ed1e451eacab485465404"
