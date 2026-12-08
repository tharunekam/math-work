import PackedSubword
import SixPinReadout

namespace Erdos132.TwelveFiveTables

open Erdos132.PackedSubword (accepts)
open Erdos132.SixPinRules (spoke)
open Erdos132.SixPinReadout (edgeList packed)
open Erdos132.ReflectedPattern (digit)

structure Bank where
  base : Nat
  stars : Array Nat
  masks : Array Nat

def Bank.mask (b : Bank) (i j : Nat) : Nat := b.masks[i*b.stars.size+j]?.getD 0

structure State where
  vertices : List Nat
  joins : List Nat
deriving DecidableEq, Inhabited

def empty : State := ⟨[],[]⟩

def State.extend (T : State) (v hueCode : Nat) : State :=
  ⟨T.vertices++[v],T.joins++[hueCode]⟩

/-- The first previous vertex gives the low base-five digit; only realized
options are enumerated, in the order used for the row certificate. -/
def linkCodes (b : Bank) (v : Nat) : List Nat → List Nat
  | []=>[0]
  | i::tail=>((List.range 5).filter (fun c=>(b.mask i v).testBit c)).flatMap
      (fun c=>(linkCodes b v tail).map (fun q=>c+5*q))

theorem link_member (b : Bank) (v : Nat) (vs cs : List Nat) (len : vs.length=cs.length)
    (fits : ∀i (hv : i<vs.length) (hc : i<cs.length),
      cs[i]<5 ∧ (b.mask vs[i] v).testBit cs[i]=true) :
    Erdos132.SixPinRules.pack5 cs∈linkCodes b v vs := by
  induction vs generalizing cs with
  | nil => cases cs <;> simp_all [linkCodes,Erdos132.SixPinRules.pack5]
  | cons i tail ih =>
    cases cs with
    | nil => simp at len
    | cons c rest =>
      obtain ⟨small,valid⟩:=fits 0 (by simp) (by simp)
      apply List.mem_flatMap.mpr
      refine ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr small,valid⟩,?_⟩
      apply List.mem_map.mpr
      refine ⟨_,ih rest (by simpa using len) ?_,rfl⟩
      intro j hj hc
      simpa using fits (j+1) (by simpa using hj) (by simpa using hc)

def children (b : Bank) (T : State) : List State :=
  (List.range b.stars.size).flatMap fun v=>
    if T.vertices.all (fun i=>decide (i<v)) then
      (linkCodes b v T.vertices).map (T.extend v) else []

def atDepth (b : Bank) : Nat → List State
  | 0=>[empty]
  | n+1=>(atDepth b n).flatMap (children b)

theorem extend_present {b : Bank} {T : State} {n v cs : Nat} (parent : T∈atDepth b n)
    (bound : v<b.stars.size) (large : ∀i∈T.vertices,i<v) (joins : cs∈linkCodes b v T.vertices) :
    T.extend v cs∈atDepth b (n+1) := by
  apply List.mem_flatMap.mpr
  refine ⟨T,parent,List.mem_flatMap.mpr ⟨v,List.mem_range.mpr bound,?_⟩⟩
  have ordered : T.vertices.all (fun i=>decide (i<v))=true :=
    List.all_eq_true.mpr (fun i member=>decide_eq_true (large i member))
  simp only [ordered,if_true]
  exact List.mem_map.mpr ⟨cs,joins,rfl⟩

def get (ls : List Nat) (i : Nat) : Nat := ls[i]?.getD 0

def hue (b : Bank) (T : State) (i j : Nat) : Nat :=
  if j<7 then digit 7 b.base i j
  else if i<7 then spoke (b.stars[get T.vertices (j-7)]?.getD 0) i
  else spoke (get T.joins (j-7)) (i-7)

def word (b : Bank) (T : State) : Nat :=
  packed ((edgeList (List.range 12)).map fun p=>hue b T p.1 p.2)

def pairHue (b : Bank) (a d h i j : Nat) : Nat :=
  if j<7 then digit 7 b.base i j
  else if i<7 then spoke (b.stars[if j=7 then a else d]?.getD 0) i
  else h

def pairWord (b : Bank) (a d h : Nat) : Nat :=
  packed ((edgeList (List.range 9)).map fun p=>pairHue b a d h p.1 p.2)

def target : Nat := 57304992257372798741535010890275880467803092099629224632896

structure Inclusion where
  n : Nat
  k : Nat
  w : Nat
  sites : Nat
  colors : Nat
deriving Inhabited

def Inclusion.matches (p : Inclusion) (n outer : Nat) : Bool :=
  decide (0<p.k) && accepts n 5 p.n p.k outer p.w p.sites p.colors

structure Paired where
  a : Nat
  d : Nat
  h : Nat
  certificate : Inclusion
deriving Inhabited

def Paired.checked (b : Bank) (j : Paired) : Bool :=
  j.certificate.matches 9 (pairWord b j.a j.d j.h)

structure Final where
  positive : Bool
  certificate : Inclusion
deriving Inhabited

def Final.checked (outer : Nat) (f : Final) : Bool :=
  (!f.positive || decide (f.certificate.n=12 ∧ f.certificate.k=5 ∧ f.certificate.w=target)) &&
  f.certificate.matches 12 outer

end Erdos132.TwelveFiveTables
#print axioms Erdos132.TwelveFiveTables.link_member
#print axioms Erdos132.TwelveFiveTables.extend_present
