import NineQuartetCensus
import Init.Data.List.FinRange

namespace Erdos132.NineQuartetCensus

def keptSites (deleted : Nat) : List (Fin 13) :=
  (List.finRange 13).filter fun v => !(deleted.testBit v.val)

def keptLabels (allowed : Nat) : List Nat :=
  (List.range 16).filter allowed.testBit

/-- Indices 9 through 12 refer to the four new sites in their sorted order. -/
def coveredSite (i j k l : Nat) (v : Fin 13) : Nat :=
  if v.val<9 then v.val else if v.val=9 then 9+i else if v.val=10 then 9+j
  else if v.val=11 then 9+k else 9+l

def Table.tenFits (d : Table) (i j k l deleted allowed : Nat) : Bool :=
  let keep := keptSites deleted
  decide (keep.length=10) && decide ((keptLabels allowed).length≤6) &&
    keep.all fun a => keep.all fun b =>
      decide (a.val≥b.val) || allowed.testBit
        (d.pair (coveredSite i j k l a) (coveredSite i j k l b))

structure Covers where
  masks : List Nat
  addresses : List Nat

/-- Each row uses at most seventeen distinct pairs of masks. A five-bit code
at the quartet's colexicographic address selects one pair in the local list. -/
def Covers.witness (w : Covers) (i j k l : Nat) : Nat :=
  let pos := location i j k l
  let index := ((w.addresses.getD (pos/64) 0) >>> (5*(pos%64)))%32
  w.masks.getD index 0

def Table.tenChecked (d : Table) (words : Covers) : Bool :=
  (List.range d.newSites).all fun l => (List.range l).all fun k =>
  (List.range k).all fun j => (List.range j).all fun i =>
    (d.certificate i j k l).testBit 12 ||
    let w := words.witness i j k l
    d.tenFits i j k l (w%8192) (w>>>13)

end Erdos132.NineQuartetCensus
