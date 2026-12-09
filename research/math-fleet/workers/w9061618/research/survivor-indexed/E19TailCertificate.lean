import E19TailDecision
import E19FastPacked

namespace E19TailCertificate
open E19LayerWitness E19CensusAdvance E19PaletteTransport E19PrunedTail E19TailDecision

/-- A numbered original exceptional row comes with its complete coloring. The
split numbers are ordinary sorted indices, so each lookup sees only a single
root-to-leaf path. -/
inductive Archive where
  | empty
  | entry (key : Nat) (model : List Nat) (code : Nat)
      (certificate : E19Packed.good 13 (model,code) = true)
  | split (pivot : Nat) (left right : Archive)

def Archive.lookup : Archive → Bank
  | .empty, _ => none
  | .entry key model code _, i => if i = key then some (model,code) else none
  | .split pivot left right, i =>
    if i < pivot then left.lookup i else right.lookup i

theorem Archive.verified (table : Archive) : Verified table.lookup := by
  induction table with
  | empty =>
    intro i model code h
    simp [Archive.lookup] at h
  | entry key old oldCode checked =>
    intro i model code h
    by_cases same : i = key
    · have equality : (old, oldCode) = (model, code) :=
        Option.some.inj (by simpa only [Archive.lookup, if_pos same] using h)
      exact equality ▸ checked
    · simp [Archive.lookup,same] at h
  | split pivot left right leftVerified rightVerified =>
    intro i model code h
    by_cases lower : i < pivot
    · exact leftVerified i model code (by simpa only [Archive.lookup,if_pos lower] using h)
    · exact rightVerified i model code (by simpa only [Archive.lookup,if_neg lower] using h)

def RowFact (p : List Nat) (x : Nat) : Prop :=
  Classified (x :: p) ∧ regular (x :: p) = true ∧
    ∀ y ∈ candidates (x :: p), Classified (y :: x :: p)

theorem certify_row {table : Archive} {p : List Nat} {x : Nat} {one : Outcome}
    {two : Nat → Outcome} (h : (accept table.lookup p x one &&
      (regular (x :: p) && (candidates (x :: p)).all fun y =>
        accept table.lookup (x :: p) y (two y))) = true) : RowFact p x := by
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨sound table.verified h.1, h.2.1, fun y hy => sound table.verified (h.2.2 y hy)⟩

/-- Each leaf proves its entire second layer. The final small computation only
checks that all first-step candidates occur in the tree. -/
inductive RowBook (p : List Nat) where
  | empty
  | entry (mask : Nat) (fact : RowFact p mask)
  | split (pivot : Nat) (left right : RowBook p)

def RowBook.contains {p : List Nat} : RowBook p → Nat → Bool
  | .empty, _ => false
  | .entry mask _, x => x == mask
  | .split pivot left right, x =>
    if x < pivot then left.contains x else right.contains x

theorem RowBook.fact {p : List Nat} (book : RowBook p) {x : Nat}
    (h : book.contains x = true) : RowFact p x := by
  induction book with
  | empty => simp [RowBook.contains] at h
  | entry mask known =>
    have equality : x = mask := beq_iff_eq.mp h
    exact equality.symm ▸ known
  | split pivot left right lh rh =>
    by_cases lower : x < pivot
    · exact lh (by simpa only [RowBook.contains,if_pos lower] using h)
    · exact rh (by simpa only [RowBook.contains,if_neg lower] using h)

theorem close {p : List Nat} (book : RowBook p) (regularity : regular p = true)
    (complete : (candidates p).all book.contains = true) : ClosedTail p :=
  ⟨regularity, fun x hx => book.fact (List.all_eq_true.mp complete x hx)⟩

end E19TailCertificate
#print axioms E19TailCertificate.Archive.verified
#print axioms E19TailCertificate.certify_row
#print axioms E19TailCertificate.RowBook.fact
#print axioms E19TailCertificate.close
