module
prelude
public import W868Draft.NineCatalogueRows

@[expose] public section
namespace W868.NineCatalogue

open W868.SevenFamily

def FilterOK (n old last : Nat) (next : Fin (last+1) → Nat) (w : Nat) : Prop :=
  if w % 4 = 0 then
    let a := rowVertex n w 0
    let b := rowVertex n w 1
    let c := rowVertex n w 2
    let d := rowVertex n w 3
    bits old a b = true ∧ bits old a c = true ∧ bits old a d = true ∧
      bits old b c = true ∧ bits old b d = true ∧ bits old c d = true
  else next (rowTarget last w) = old

instance (n old last : Nat) (next : Fin (last+1) → Nat) (w : Nat) :
    Decidable (FilterOK n old last next w) := by
  unfold FilterOK
  split <;> infer_instance

theorem checked_filter {n old last : Nat} {next : Fin (last+1) → Nat} {w : Nat}
    (ok : FilterOK n old last next w) :
    HasFour (bits (n := n+1) old) ∨ ∃ j, next j = old := by
  unfold FilterOK at ok
  split at ok
  · exact Or.inl ⟨_,_,_,_,ok⟩
  · exact Or.inr ⟨rowTarget last w,ok⟩

end W868.NineCatalogue

#print axioms W868.NineCatalogue.checked_filter
