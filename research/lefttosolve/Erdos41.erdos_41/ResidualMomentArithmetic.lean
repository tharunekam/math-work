module
prelude
public import Init
@[expose] public section
namespace Erdos41.ResidualMomentArithmetic

structure Spec where
  p : Nat
  degree : Nat
  poly : List Nat
  deriving Repr

def pack (p : Nat) (digits : List Nat) : Nat := digits.foldr (fun d z => d+p*z) 0

def add (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y => (x%p+y%p)%p + p*add p n (x/p) (y/p)

def scale (p c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (c*(x%p))%p + p*scale p c n (x/p)

def mulX (s : Spec) (x : Nat) : Nat :=
  let q := s.p^s.degree
  let high := x / (q / s.p)
  add s.p s.degree ((x*s.p)%q) (scale s.p (s.p-high) s.degree (pack s.p s.poly))

def mulDigits (s : Spec) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y =>
    if y < s.p then scale s.p y s.degree x else
      add s.p s.degree (scale s.p (y%s.p) s.degree x) (mulDigits s n (mulX s x) (y/s.p))

def mul (s : Spec) (x y : Nat) : Nat :=
  if s.degree == 1 then (x*y)%s.p else mulDigits s s.degree x y

def powBits (s : Spec) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k+1, x, e =>
    if e == 0 then 1 else
      let r := powBits s k (mul s x x) (e/2)
      if e%2 == 1 then mul s x r else r

def pow (s : Spec) (x e : Nat) : Nat := powBits s (e.log2+1) x e

def moment (s : Spec) (row : List Nat) (j : Nat) : Nat :=
  row.foldl (fun total x => add s.p s.degree total (pow s x j)) 0

def eval (s : Spec) (f : List Nat) (x : Nat) : Nat :=
  f.foldr (fun c z => add s.p s.degree (mul s x z) c) 0

def modulusOK (s : Spec) : Bool :=
  let p := s.p
  let f := s.poly ++ [1]
  ((List.range' 2 (p-2)).all (fun j => p%j != 0)) &&
    (s.poly.length == s.degree) &&
    ((s.degree == 1) ||
      ((List.range p).all (fun x => eval ⟨p,1,[0]⟩ f x != 0)) &&
      ((s.degree < 4) ||
       (List.range p).all (fun a => (List.range p).all (fun b =>
         eval ⟨p,2,[b,a]⟩ f p != 0))))

def mixed (s : Spec) : List Nat :=
  5 :: (List.range' 1 (s.degree/2)).map (fun j => 1+s.p^j)

def witness (s : Spec) (a b : List Nat) : Bool :=
  modulusOK s && (a.length == 5) && (b.length == 5) &&
    (a++b).all (fun x => x<s.p^s.degree) &&
    ([1,2,3,4] : List Nat).all (fun j => moment s a j == moment s b j) &&
    (mixed s).all (fun j => moment s a j != moment s b j)

def tuples (p : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, lo => (List.range' lo (p-lo)).flatMap (fun x => (tuples p k x).map (x::·))

def freshCodes : List Nat → Nat → Bool
  | [], _ => true
  | x::xs, mask => !(mask.testBit x) && freshCodes xs (mask ||| (2^x))

def sevenCodes : List Nat :=
  (tuples 7 5 0).map fun a =>
    pack 7 (([1,2,3,4] : List Nat).map (moment ⟨7,1,[0]⟩ a))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem seven : sevenCodes.length=462 ∧ freshCodes sevenCodes 0=true := by decide +kernel

end Erdos41.ResidualMomentArithmetic
#print axioms Erdos41.ResidualMomentArithmetic.seven
