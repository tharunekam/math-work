module
prelude
public import PrimitiveSignedCompletion
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.NativeHigherTuran

open PrimitiveSignedCompletion

private theorem onCat {S : Nat → Prop} {p q : List Nat}
    (hp : On S p) (hq : On S q) : On S (p++q) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hp a h
  · exact hq a h

/-- A primitive signed source cannot have more positive sites, counted with multiplicity,
than any other representation within the joint B_h budget. -/
theorem positive_length {A : Nat → Prop} {h : Nat} (bh : BH h A)
    (p n u v : List Nat) (proper : Proper p n)
    (sp : On A p) (sn : On A n) (su : On A u) (sv : On A v)
    (left : p.length + v.length = h) (right : u.length + n.length = h)
    (eq : (p.sum : Int) - n.sum = (u.sum : Int) - v.sum) :
    p.length ≤ u.length := by
  have perm := bh (p++v) (u++n)
    (by simpa only [List.length_append] using left)
    (by simpa only [List.length_append] using right)
    (onCat sp sv) (onCat su sn) (by simp only [List.sum_append]; omega)
  let keep := fun a => decide (a ∈ p)
  have hp : p.filter keep = p := List.filter_eq_self.mpr (by
    intro a ha
    exact decide_eq_true ha)
  have hn : n.filter keep = [] := List.filter_eq_nil_iff.mpr (by
    intro a ha h
    exact proper a (of_decide_eq_true h) ha)
  have lengths := (perm.filter keep).length_eq
  simp only [List.filter_append, hp, hn, List.append_nil, List.length_append] at lengths
  have limit := List.length_filter_le keep u
  omega

theorem avoids {A : Nat → Prop} {k s : Nat} (smaller : s < k) (bh : BH (k+s) A)
    (p n u v : List Nat) (proper : Proper p n)
    (sp : On A p) (sn : On A n) (su : On A u) (sv : On A v)
    (lp : p.length = k) (ln : n.length = k) (lu : u.length = s) (lv : v.length = s) :
    (p.sum : Int) - n.sum ≠ (u.sum : Int) - v.sum := by
  intro eq
  have bound := positive_length bh p n u v proper sp sn su sv (by omega) (by omega) eq
  omega

#print axioms positive_length
#print axioms avoids
end Erdos41.NativeHigherTuran
