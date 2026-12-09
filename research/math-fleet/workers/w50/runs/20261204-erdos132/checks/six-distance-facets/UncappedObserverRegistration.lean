module
prelude
public import UncappedSevenFinish
public import Init.Data.List.Nat.Range
public import Init.Data.List.Lemmas
public import Init.Data.List.BasicAux
public import Init.Data.Bool
public import Init.Tactics
@[expose] public section
set_option maxHeartbeats 0
namespace Erdos132.UncappedObserverRegistration
open Erdos132.UncappedSevenFinish (Tail accepts)

inductive Index (α : Type) where
  | empty
  | node (key : Nat) (value : α) (left right : Index α)

def Index.find {α : Type} (k : Nat) : Index α→Option α
  | .empty => none
  | .node j v l r => if k=j then some v else if k<j then Index.find k l else Index.find k r

structure Arc where
  site : Nat
  hue : Nat
  deriving DecidableEq, BEq

def edgeKey (a b h : Nat) := (a*131072+b)*5+h
def tripleKey (a b c ab ac bc : Nat) := ((a*131072+b)*131072+c)*125+ab*25+ac*5+bc
def massKey (hues : List Nat) := (hues.map (fun c=>64^c)).sum

structure Bank where
  initial : List Nat
  stars : List Nat
  arcs : Index (List Arc)
  singleGram : Index Nat
  pairGram : Index Nat
  tripleGram : Index Nat
  rayMass : Index Nat
  baseMass : Nat
  histograms : Index Nat
  terminal : Erdos132.UncappedSevenFinish.Tree

def next (b : Bank) (a : Nat) : List Arc := (b.arcs.find a).getD []
def joined (b : Bank) (a v h : Nat) : Bool := (next b a).any fun entry=>decide (entry=Arc.mk v h)
def signed (index : Index Nat) (k : Nat) := (index.find k).isSome
def advance (b : Bank) (a v w ab ac bc : Nat) : Bool :=
  accepts b.terminal a v ab ⟨w,ac,bc⟩
def projectedMass (b : Bank) (a v w ab ac bc : Nat) : Nat :=
  b.baseMass+(b.rayMass.find a).getD 0+(b.rayMass.find v).getD 0+(b.rayMass.find w).getD 0+
  64^ab+64^ac+64^bc
def paid (b : Bank) (a v w ab ac bc : Nat) : Bool :=
  (b.histograms.find (projectedMass b a v w ab ac bc)).isSome

def firstPass (b : Bank) : Bool := b.initial.all fun a=>decide (a∈b.stars) || signed b.singleGram a
def pairPass (b : Bank) (a : Nat) : Bool :=
  b.stars.all fun v=>if a<v then (List.range 5).all fun h=>
    joined b a v h || signed b.pairGram (edgeKey a v h)
  else true

def triplePass (b : Bank) (a : Nat) (v w : Arc) : Bool :=
  if v.site<w.site then (next b v.site).all fun edge=>
    if edge.site=w.site then
      advance b a v.site w.site v.hue w.hue edge.hue ||
        (signed b.tripleGram (tripleKey a v.site w.site v.hue w.hue edge.hue) ||
         paid b a v.site w.site v.hue w.hue edge.hue)
    else true
  else true

def fromPair (b : Bank) (a : Nat) (v : Arc) := (next b a).all (triplePass b a v)
def fromStar (b : Bank) (a : Nat) := (next b a).all (fromPair b a)

theorem first {b : Bank} (ok : firstPass b=true) {a : Nat} (entry : a∈b.initial)
    (sound : signed b.singleGram a=false) : a∈b.stars := by
  have both:=List.all_eq_true.mp ok a entry
  simpa only [sound,Bool.or_false,decide_eq_true_eq] using both

theorem pair {b : Bank} {a v h : Nat} (ok : pairPass b a=true) (present : v∈b.stars)
    (asc : a<v) (low : h<5) (sound : signed b.pairGram (edgeKey a v h)=false) :
    Arc.mk v h∈next b a := by
  have row:=List.all_eq_true.mp ok v present
  rw [if_pos asc] at row
  have choice:=List.all_eq_true.mp row h (List.mem_range.mpr low)
  simp only [sound,Bool.or_false] at choice
  obtain ⟨entry,present,eq⟩:=List.any_eq_true.mp choice
  exact of_decide_eq_true eq ▸ present

theorem triple {b : Bank} {a v w ab ac bc : Nat} (ok : fromStar b a=true)
    (av : Arc.mk v ab∈next b a) (aw : Arc.mk w ac∈next b a) (vw : Arc.mk w bc∈next b v)
    (asc : v<w) (sound : signed b.tripleGram (tripleKey a v w ab ac bc)=false) :
    advance b a v w ab ac bc=true ∨ paid b a v w ab ac bc=true := by
  have one:=List.all_eq_true.mp ok (Arc.mk v ab) av
  have two:=List.all_eq_true.mp one (Arc.mk w ac) aw
  change triplePass b a (Arc.mk v ab) (Arc.mk w ac)=true at two
  simp only [triplePass,if_pos asc] at two
  have last:=List.all_eq_true.mp two (Arc.mk w bc) vw
  simpa [sound,Bool.or_eq_true_iff] using last

end Erdos132.UncappedObserverRegistration
#print axioms Erdos132.UncappedObserverRegistration.first
#print axioms Erdos132.UncappedObserverRegistration.pair
#print axioms Erdos132.UncappedObserverRegistration.triple
end
