import PackedSubword

namespace Erdos132.DirectSixNormalization

open Erdos132.PackedSubword (accepts)
open Erdos132.ReflectedPattern (digit)

structure Shape where
  n : Nat
  k : Nat
  word : Nat

structure Catalogue where
  positiveCount : Nat
  positiveWord : Nat → Nat
  negativeCount : Nat
  negativeShape : Nat → Shape

/-- At four sites all six edges are input. Thereafter the old edges already
have the exact packed word of their chosen representative. -/
def input (n old raw : Nat) : Nat :=
  let values := if n=4 then (List.range 6).map (fun j=>raw/4^j%4) else
    (List.range n).flatMap fun i=>((List.range n).filter fun j=>decide (i<j)).map fun j=>
      if j+1=n then raw/4^i%4 else digit (n-1) old i j
  values.foldr (fun c t=>c+8*t) 0

def rawCount (n : Nat) : Nat := if n=4 then 4096 else 4^(n-1)

/-- Bit 0 is the signed/positive status, then 14 bits for the row index,
24 bits for the site injection, and 16 bits for the hue injection. For
positive rows all four hue slots are explicitly permuted, even when unused. -/
def forbidden (row : Nat) : Bool := row.testBit 0
def target (row : Nat) := (row/2)%16384
def sites (row : Nat) := (row/32768)%16777216
def colors (row : Nat) := row/549755813888

def valid (c : Catalogue) (n old raw row : Nat) : Bool :=
  if forbidden row then
    let z:=c.negativeShape (target row)
    decide (target row<c.negativeCount ∧ 0<z.k) &&
      accepts n 4 z.n z.k (input n old raw) z.word (sites row) (colors row)
  else
    decide (target row<c.positiveCount) && accepts n 4 n 4 (input n old raw)
      (c.positiveWord (target row)) (sites row) (colors row)

structure Page where
  start : Nat
  rows : Array Nat

def Page.checked (p : Page) (c : Catalogue) (n old : Nat) : Bool :=
  (List.range p.rows.size).all fun j=>valid c n old (p.start+j) (p.rows[j]?.getD 0)

def Page.includes (p : Page) (raw : Nat) : Bool :=
  decide (p.start≤raw ∧ raw<p.start+p.rows.size)

def layout (n : Nat) (pages : List Page) : Bool :=
  (List.range (rawCount n)).all fun raw=>pages.any (fun p=>p.includes raw)

theorem lookup {c : Catalogue} {n old raw : Nat} {pages : List Page}
    (all : pages.all (fun p=>p.checked c n old)=true) (covers : layout n pages=true)
    (bounded : raw<rawCount n) : ∃row,valid c n old raw row=true := by
  have entry:=List.all_eq_true.mp covers raw (List.mem_range.mpr bounded)
  obtain ⟨p,hp,present⟩:=List.any_eq_true.mp entry
  have span : p.start≤raw ∧ raw<p.start+p.rows.size := of_decide_eq_true present
  have inside : raw-p.start<p.rows.size := by omega
  have hit:=List.all_eq_true.mp (List.all_eq_true.mp all p hp) (raw-p.start) (List.mem_range.mpr inside)
  exact ⟨_,by simpa only [show p.start+(raw-p.start)=raw by omega] using hit⟩

end Erdos132.DirectSixNormalization
#print axioms Erdos132.DirectSixNormalization.lookup
