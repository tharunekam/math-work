import Mathlib

namespace Erdos132.CircleSpokeTable

structure Row where
  order : Nat
  prime : Nat
  generator : Nat
  upper : Nat
deriving DecidableEq, Repr

/-- The conjugate coordinates of the vertices are powers of a primitive unit
and its inverse. Positive primitive chord lengths form their own finite list. -/
def sites (s : Row) : List (Nat × Nat) :=
  (List.range s.order).map fun j =>
    (s.generator^j % s.prime, s.generator^(s.order-j) % s.prime)

def lengthCode (p x y u v : Nat) : Nat :=
  (1+x*y+2*p*p-(x*v+y*u)) % p

def pinnedCode (p x old : Nat) : Nat :=
  (1+old*((x+p-1) % p)^(p-2)) % p

def oldCodes (s : Row) : List Nat :=
  (((sites s).drop 1).take (s.order/2)).map fun q => lengthCode s.prime 1 1 q.1 q.2

def oldFlags (s : Row) : Array Bool :=
  ((List.range s.prime).map fun d => (oldCodes s).contains d).toArray

def rootFlags (s : Row) : Array Bool :=
  ((List.range s.prime).map fun x => ((sites s).map Prod.fst).contains x).toArray

def exceptional (s : Row) (x y : Nat) : Bool :=
  (x==0 && y==0) || ((rootFlags s)[x]! && x*y%s.prime = =1)

def hitCount (s : Row) (x y : Nat) : Nat :=
  (sites s).countP fun q => (oldFlags s)[lengthCode s.prime x y q.1 q.2]!

def validParameters (s : Row) : Bool :=
  decide (Nat.Prime s.prime ∧ 3<s.prime ∧ s.order < s.prime) &&
  (((sites s).map Prod.fst).eraseDups.length == s.order) &&
  (s.generator^s.order % s.prime == 1) &&
  !((oldCodes s).contains 0) && ((oldCodes s).eraseDups.length == s.order/2)

def boundAt (s : Row) (d x : Nat) : Bool :=
  let y := pinnedCode s.prime x d
  if x=1 then true else
    if exceptional s x y then true else decide (hitCount s x y ≤ s.upper)

def check (s : Row) : Bool := validParameters s &&
  (oldCodes s).all (fun d => (List.range s.prime).all (boundAt s d))

def cardinalities (s : Row) : Bool :=
  (List.range (2*s.order+1)).all fun n => (List.range (s.order+1)).all fun h =>
    decide ((5 ≤ n ∧ h < n ∧ 2*n < 3*h ∧ s.order ≤ n) →
      s.upper+2*(n/2-s.order/2)<h ∨ (n=8 ∧ h=6 ∧ s.order = 6 ∧ s.upper ≤ 4))

def certified (s : Row) : Bool := check s && cardinalities s

private theorem both {a b : Bool} (h : (a && b) = true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

/-- A successful row bounds every nonspecial modular observer pinned at vertex zero. -/
theorem certified_spokes (s : Row) (hs : certified s=true) {d x : Nat}
    (hd : d ∈ oldCodes s) (hx : x < s.prime) (h1 : x ≠ 1)
    (regular : exceptional s x (pinnedCode s.prime x d)=false) :
    hitCount s x (pinnedCode s.prime x d) ≤ s.upper := by
  have hc := (both hs).1
  have hrows := (both hc).2
  have hrow := List.all_eq_true.mp hrows d hd
  have hxrow := List.all_eq_true.mp hrow x (List.mem_range.mpr hx)
  simpa [boundAt, h1, regular] using hxrow

theorem certified_cardinalities (s : Row) (hs : certified s=true) {n h : Nat}
    (hn : 5 ≤ n) (hout : h<n) (hden : 2*n<3*h) (ht : s.order ≤ n) (hsite : h ≤ s.order) :
    s.upper+2*(n/2-s.order/2)<h ∨ (n=8 ∧ h=6 ∧ s.order = 6 ∧ s.upper ≤ 4) := by
  have hc := (both hs).2
  have hrow := List.all_eq_true.mp hc n (List.mem_range.mpr (by omega))
  have hcell := List.all_eq_true.mp hrow h (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true hcell) ⟨hn,hout,hden,ht⟩

theorem certified_only_hexagon (s : Row) (hs : certified s=true) {n h d x : Nat}
    (hn : 5 ≤ n) (hout : h<n) (hden : 2*n<3*h) (ht : s.order ≤ n) (hsite : h ≤ s.order)
    (hd : d ∈ oldCodes s) (hx : x<s.prime) (h1 : x≠1)
    (regular : exceptional s x (pinnedCode s.prime x d)=false)
    (many : h ≤ hitCount s x (pinnedCode s.prime x d) + 2*(n/2-s.order/2)) :
    n=8 ∧ h=6 ∧ s.order = 6 ∧ s.upper ≤ 4 := by
  have maxhits := certified_spokes s hs hd hx h1 regular
  rcases certified_cardinalities s hs hn hout hden ht hsite with hsmall | hspecial
  · omega
  · exact hspecial

#print axioms certified_spokes
#print axioms certified_cardinalities
#print axioms certified_only_hexagon

end Erdos132.CircleSpokeTable
