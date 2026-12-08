import SevenAnchorPairs
import PackedSubword

namespace Erdos132.ShortStarCover

open Erdos132.SevenAnchorPairs (Bank heavy)
open Erdos132.ReflectedPattern (Certificate checked digit)
open Erdos132.PackedSubword (accepts)

structure Witness where
  n : Nat
  k : Nat
  cert : Certificate
  sites : Nat
  colors : Nat

structure Ban where
  u : Nat
  v : Nat
  witnesses : List Witness

structure Context where
  bank : Bank
  bans : List Ban

def pairWord (b : Bank) (s t hue : Nat) : Nat :=
  let old := b.original.foldr (fun c r => c+8*r) 0
  let edges := (List.range 9).flatMap fun i =>
    ((List.range 9).filter (fun j => decide (i<j))).map fun j =>
      if j<7 then digit 7 old i j else
        if i<7 then (if j=7 then s else t)/(5^i)%5 else hue
  edges.foldr (fun c r => c+8*r) 0

def verifies (outer : Nat) (w : Witness) : Bool :=
  decide (0<w.n ∧ 0<w.k ∧ w.k≤8) &&
    (checked w.n w.k w.cert && accepts 9 5 w.n w.k outer w.cert.word w.sites w.colors)

def witnessed (b : Bank) (g : Ban) (c : Nat) : Bool :=
  match g.witnesses[c]? with
  | none => false
  | some w => verifies (pairWord b g.u g.v c) w

def Ban.sound (b : Bank) (g : Ban) : Bool := (List.range 5).all (witnessed b g)

def inFour (g : Ban) (a b c d : Nat) : Bool := decide (
  (g.u=a ∧ g.v=b) ∨ (g.u=a ∧ g.v=c) ∨ (g.u=a ∧ g.v=d) ∨
  (g.u=b ∧ g.v=c) ∨ (g.u=b ∧ g.v=d) ∨ (g.u=c ∧ g.v=d))

def Context.covers (p : Context) : Bool :=
  p.bank.stars.all fun a => p.bank.stars.all fun b => p.bank.stars.all fun c => p.bank.stars.all fun d =>
    !(decide (a<b ∧ b<c ∧ c<d)) || heavy p.bank a b c d || p.bans.any fun g => inFour g a b c d

def Context.valid (p : Context) : Bool := p.covers && p.bans.all (Ban.sound p.bank)

theorem forces (p : Context) (valid : p.valid=true) {a b c d : Nat}
    (ha : a∈p.bank.stars) (hb : b∈p.bank.stars) (hc : c∈p.bank.stars) (hd : d∈p.bank.stars)
    (ordered : a<b ∧ b<c ∧ c<d) (light : heavy p.bank a b c d=false) :
    ∃ g∈p.bans,inFour g a b c d=true ∧ g.sound p.bank=true := by
  obtain ⟨cover,sound⟩ := Bool.and_eq_true_iff.mp valid
  have tested := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cover a ha) b hb) c hc) d hd
  have has : p.bans.any (fun g => inFour g a b c d)=true := by simpa [ordered,light] using tested
  obtain ⟨g,hg,belongs⟩ := List.any_eq_true.mp has
  exact ⟨g,hg,belongs,List.all_eq_true.mp sound g hg⟩

theorem witness_for_color {b : Bank} {g : Ban} (ok : g.sound b=true) {c : Nat} (hc : c<5) :
    ∃ w,verifies (pairWord b g.u g.v c) w=true := by
  have v := List.all_eq_true.mp ok c (List.mem_range.mpr hc)
  unfold witnessed at v
  cases h : g.witnesses[c]? with
  | none => simp [h] at v
  | some w => exact ⟨w,by simpa only [h] using v⟩

end Erdos132.ShortStarCover
#print axioms Erdos132.ShortStarCover.forces
#print axioms Erdos132.ShortStarCover.witness_for_color
