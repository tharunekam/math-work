import AnchorDeckClosure

namespace Erdos132.AnchorFields
open Erdos132.AnchoredDeck

def sameFields (n : Nat) (a b : Fields) : Bool :=
  (List.range n).all fun j => decide (a.key j = b.key j) &&
    (List.range j).all (fun i => decide (a.hue i j = b.hue i j))

theorem agrees_of_same {n : Nat} {a b : Fields} (h : sameFields n a b = true) : Agrees n a b := by
  constructor
  · intro i hi
    have row := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp row).1
  · intro i j ij jn
    have row := List.all_eq_true.mp h j (List.mem_range.mpr jn)
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp row).2 i (List.mem_range.mpr ij))

def oldTest (w : Nat) : Bool :=
  decide (packed 5 60 (readCard w) = w ∧ packed 4 40 (readCard w) = prefixCard w)

def groupedTest (old rows : List Nat) : Bool :=
  rows.all (fun a => old.all (fun b =>
    if prefixCard a = prefixCard b ∧ signature a 4 < signature b 4 then
      (List.range 5).all (fun h => sameFields 6 (readCard (join a b h)) (joined (readCard a) (readCard b) h))
    else true))

theorem canonical_of_test {old : List Nat} (pass : old.all oldTest = true) {w : Nat} (hw : w ∈ old) :
    CanonicalOld w := of_decide_eq_true (List.all_eq_true.mp pass w hw)

theorem joins_of_test {rows old : List Nat} (pass : groupedTest old rows = true)
    {a b : Nat} (ha : a ∈ rows) (hb : b ∈ old) (shared : prefixCard a=prefixCard b)
    (ordered : signature a 4 < signature b 4) (h : Nat) (hh : h<5) : GoodJoin a b h := by
  have edges := List.all_eq_true.mp (List.all_eq_true.mp pass a ha) b hb
  rw [if_pos (And.intro shared ordered)] at edges
  exact agrees_of_same (List.all_eq_true.mp edges h (List.mem_range.mpr hh))

end Erdos132.AnchorFields
#print axioms Erdos132.AnchorFields.agrees_of_same
#print axioms Erdos132.AnchorFields.joins_of_test
