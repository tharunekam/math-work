module
prelude
public import W868Draft.NineCatalogue

@[expose] public section
namespace W868.NineCatalogue

open W868.SevenFamily

def rowVertex (n w pos : Nat) : Fin (n+1) :=
  ⟨((w >>> (4*pos+2)) % 16) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def rowColour (n w : Nat) (i : Fin (n+1)) : Fin 3 :=
  ⟨((w >>> (2*i.val+2)) % 4) % 3,Nat.mod_lt _ (by decide)⟩

def rowTarget (last w : Nat) : Fin (last+1) :=
  ⟨((w >>> 2) % 16384) % (last+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def rowPermutation (w : Nat) : Nat := (w >>> 16) % 68719476736

def rowInverse (w : Nat) : Nat := w >>> 52

def RowOK (allowThree : Bool) (n old m last : Nat)
    (next : Fin (last+1) → Nat) (w : Nat) : Prop :=
  if w % 4 = 0 then
    let a := rowVertex n w 0
    let b := rowVertex n w 1
    let c := rowVertex n w 2
    let d := Fin.last n
    extension n old m a b = true ∧ extension n old m a c = true ∧
      extension n old m a d = true ∧ extension n old m b c = true ∧
      extension n old m b d = true ∧ extension n old m c d = true
  else if w % 4 = 1 then
    allowThree = true ∧ ∀ i j, extension n old m i j = true → rowColour n w i ≠ rowColour n w j
  else
    PermutationOK n old m (next (rowTarget last w)) (rowPermutation w) (rowInverse w)

instance (allowThree : Bool) (n old m last : Nat)
    (next : Fin (last+1) → Nat) (w : Nat) : Decidable (RowOK allowThree n old m last next w) := by
  unfold RowOK
  split <;> infer_instance

theorem checked_row {allowThree : Bool} {n old m last : Nat}
    {next : Fin (last+1) → Nat} {w : Nat} (ok : RowOK allowThree n old m last next w) :
    HasFour (extension n old m) ∨
      (allowThree = true ∧ ThreeColourable (extension n old m)) ∨
      ∃ j, Represents (bits (next j)) (extension n old m) := by
  unfold RowOK at ok
  split at ok
  · exact Or.inl ⟨_,_,_,_,ok⟩
  · split at ok
    · exact Or.inr (Or.inl ⟨ok.1,rowColour n w,ok.2⟩)
    · exact Or.inr (Or.inr ⟨rowTarget last w,checked_permutation ok⟩)

theorem checked_free_row {n old m last : Nat}
    {next : Fin (last+1) → Nat} {w : Nat} (ok : RowOK false n old m last next w) :
    HasFour (extension n old m) ∨
      ∃ j, Represents (bits (next j)) (extension n old m) := by
  rcases checked_row ok with h | ⟨impossible,_⟩ | h
  · exact Or.inl h
  · cases impossible
  · exact Or.inr h

theorem checked_terminal_row {n old m last : Nat}
    {next : Fin (last+1) → Nat} {w : Nat} (ok : RowOK true n old m last next w) :
    HasFour (extension n old m) ∨ ThreeColourable (extension n old m) ∨
      ∃ j, Represents (bits (next j)) (extension n old m) := by
  rcases checked_row ok with h | ⟨_,h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end W868.NineCatalogue

#print axioms W868.NineCatalogue.checked_free_row
#print axioms W868.NineCatalogue.checked_terminal_row
