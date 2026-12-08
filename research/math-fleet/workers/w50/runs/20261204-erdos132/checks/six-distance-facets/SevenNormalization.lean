import DirectSixNormalization

namespace Erdos132.SevenNormalization

open Erdos132.DirectSixNormalization (Catalogue Page input layout forbidden target)
open Erdos132.PackedSubword (accepts)

/-- A seven-site permutation occupies 28 bits, with the four hue slots
following it. The first 15 bits carry the source index and its status. -/
def sites (row : Nat) : Nat := (row/32768)%268435456
def colors (row : Nat) : Nat := row/8796093022208

def valid (spec : Catalogue) (old raw row : Nat) : Bool :=
  if forbidden row then
    let bad:=spec.negativeShape (target row)
    decide (target row<spec.negativeCount ∧ 0<bad.k) &&
      accepts 7 4 bad.n bad.k (input 7 old raw) bad.word (sites row) (colors row)
  else
    decide (target row<spec.positiveCount) &&
      accepts 7 4 7 4 (input 7 old raw) (spec.positiveWord (target row)) (sites row) (colors row)

def checked (p : Page) (spec : Catalogue) (old : Nat) : Bool :=
  (List.range p.rows.size).all fun i=>valid spec old (p.start+i) (p.rows[i]?.getD 0)

theorem find_row {s : Catalogue} {old raw : Nat} {pages : List Page}
    (okay : pages.all (fun p=>checked p s old)=true) (complete : layout 7 pages=true)
    (under : raw<4096) : ∃r,valid s old raw r=true := by
  have h:=List.all_eq_true.mp complete raw (List.mem_range.mpr under)
  obtain ⟨p,hp,inPage⟩:=List.any_eq_true.mp h
  have span : p.start≤raw ∧ raw<p.start+p.rows.size := of_decide_eq_true inPage
  have eligible : raw-p.start<p.rows.size := by omega
  have found:=List.all_eq_true.mp (List.all_eq_true.mp okay p hp) (raw-p.start) (List.mem_range.mpr eligible)
  exact ⟨_,by simpa only [show p.start+(raw-p.start)=raw by omega] using found⟩

end Erdos132.SevenNormalization
#print axioms Erdos132.SevenNormalization.find_row
