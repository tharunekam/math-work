module
prelude
public import W868Draft.NineCatalogueBoolean
public import W868Draft.NineCatalogueFilter

@[expose] public section
namespace W868.NineCatalogue

open W868.SevenFamily

def filterCheck (n old last : Nat) (next : Fin (last+1) → Nat) (w : Nat) : Bool :=
  if w % 4 = 0 then
    let a := rowVertex n w 0
    let b := rowVertex n w 1
    let c := rowVertex n w 2
    let d := rowVertex n w 3
    rawAdjacent old a.val b.val && rawAdjacent old a.val c.val &&
      rawAdjacent old a.val d.val && rawAdjacent old b.val c.val &&
      rawAdjacent old b.val d.val && rawAdjacent old c.val d.val
  else next (rowTarget last w) == old

theorem filterCheck_sound {n old last : Nat} {next : Fin (last+1) → Nat} {w : Nat}
    (checked : filterCheck n old last next w = true) : FilterOK n old last next w := by
  unfold filterCheck at checked
  unfold FilterOK
  split at checked
  next tag =>
    simp only [tag,ite_true]
    simpa only [Bool.and_eq_true,bits_eq_raw,and_assoc] using checked
  next tag =>
    simp only [tag,ite_false]
    exact beq_iff_eq.mp checked

end W868.NineCatalogue

#print axioms W868.NineCatalogue.filterCheck_sound
