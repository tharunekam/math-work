import UncappedHeavyCatalog
import UncappedHeavyRaw
import PinReducerGeometry
import SixPinExcluded

namespace Erdos132.UncappedHeavyCover
open Erdos132.PinReducer (Bank Model checkedRule checkedColumn conforms realizes_rule)
open Erdos132.SixPinRules (Rule spoke)
open Erdos132.SixPinExcluded (Denied columnDenied)

/-- Each selected cylinder is an actual rule from a signed six-point contradiction. -/
def Linked (base : Nat) (c : Cylinder) : Prop :=
  ∃r : Rule, r.mask=c.mask ∧ r.pad=c.word ∧ 0<r.palette ∧ checkedRule 7 base r=true ∧
    Denied r.order r.palette r.word

def Book.Links (base : Nat) : Book→Prop
  | .empty => True
  | .node _ v left right => Linked base v ∧ Book.Links base left ∧ Book.Links base right

theorem Book.Links.member {base : Nat} (b : Book) (all : b.Links base) {i : Nat} {v : Cylinder}
    (found : b.lookup i=some v) : Linked base v := by
  induction b with
  | empty => cases found
  | node key val left right il ir =>
    unfold Book.lookup at found
    split at found
    · cases found
      exact all.1
    · split at found
      · exact il all.2.1 found
      · exact ir all.2.2 found

theorem linked_of_old_column {b : Bank} (order : b.n=7) (valid : b.checked=true)
    (excluded : ∀col∈b.columns,columnDenied col)
    {c : Cylinder} (hit : ∃col∈b.columns,∃r∈col.rules,r.mask=c.mask ∧ r.pad=c.word) :
    Linked b.base c := by
  obtain ⟨col,hcol,r,hr,mask,pad⟩:=hit
  have column:=List.all_eq_true.mp valid col hcol
  have rows:=(Bool.and_eq_true_iff.mp column).2
  obtain ⟨compatible,okay⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows r hr)
  have pos:=(of_decide_eq_true compatible).2
  exact ⟨r,mask,pad,pos,by simpa only [order] using okay,
    Erdos132.SixPinExcluded.Every.member (excluded col hcol) hr⟩

theorem signed_excludes {base raw : Nat} (model : Model 7 base raw)
    {c : Cylinder} (link : Linked base c) : ¬c.matches (spokesOf raw) := by
  intro matches
  obtain ⟨r,mask,pad,pos,checked,denied⟩:=link
  letI : NeZero r.palette:=⟨Nat.ne_of_gt pos⟩
  apply denied
  apply realizes_rule r checked _ model
  apply List.all_eq_true.mpr
  intro i hi
  cases h : r.mask.testBit i with
  | false => simp [h]
  | true =>
    have same:=matches i (List.mem_range.mp hi) (by simpa only [←mask] using h)
    have val : spoke raw i=spoke r.pad i := by simpa only [spokesOf,digit,spoke,pad] using same
    simp [h,val]

theorem retain_raw (b : Book) (allowed base keys : List Nat) {packed raw h : Nat}
    (small : h<5) (ok : GoodKeys b allowed keys) (enough : coverHue base keys h=true)
    (high : 14≤base.count h+population (spokesOf raw) h) (model : Model 7 packed raw)
    (source : ∀ id c, b.lookup id=some c → Linked packed c)
    (short : raw<78125) (width : ∀v∈allowed,v<78125) : raw∈allowed := by
  apply registered_raw short width
  exact certified_heavy b allowed base keys h small enough ok _ high
    (fun id c seen=>signed_excludes model (source id c seen))

end Erdos132.UncappedHeavyCover
#print axioms Erdos132.UncappedHeavyCover.signed_excludes
#print axioms Erdos132.UncappedHeavyCover.retain_raw
