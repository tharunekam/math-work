module
prelude
public import Init

@[expose] public section

namespace W868.SevenFamily

abbrev V := Fin 7
abbrev Colour := Fin 4
abbrev Subset := Fin 128

def contains (s : Subset) (v : V) : Prop := s.val.testBit v.val = true

def pairIndex (i j : Nat) : Nat :=
  let b := max i j
  b * (b - 1) / 2 + min i j

def adjacent (E : Nat) (i j : V) : Bool := i != j && E.testBit (pairIndex i j)

def paint (codes : Array Nat) (k v : V) : Colour :=
  ⟨(codes[k.val]?.getD 0 >>> (2*v.val)) % 4, Nat.mod_lt _ (by decide)⟩

def slot (w o : Nat) : V :=
  ⟨((w >>> o) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def missing (w : Nat) (i : V) : Colour :=
  ⟨(w >>> (7 + 2*i.val)) % 4, Nat.mod_lt _ (by decide)⟩

def Proper (E : Nat) (codes : Array Nat) : Prop :=
  ∀ k i j : V, adjacent E i j = true → paint codes k i ≠ paint codes k j

def RowOK (E : Nat) (codes : Array Nat) (s : Subset) (w : Nat) : Prop :=
  if w.testBit 0 then
    contains s (slot w 1) ∧ contains s (slot w 4) ∧ contains s (slot w 7) ∧
    adjacent E (slot w 1) (slot w 4) = true ∧ adjacent E (slot w 1) (slot w 7) = true ∧
    adjacent E (slot w 4) (slot w 7) = true
  else
    ∀ k : V, k ≠ slot w 1 → k ≠ slot w 4 →
      ∀ v : V, contains s v → paint codes k v ≠ missing w k

instance (s : Subset) (v : V) : Decidable (contains s v) := by
  unfold contains
  infer_instance

instance (E : Nat) (c : Array Nat) : Decidable (Proper E c) := by
  unfold Proper
  infer_instance

instance (E : Nat) (c : Array Nat) (s : Subset) (w : Nat) : Decidable (RowOK E c s w) := by
  unfold RowOK
  split <;> infer_instance

def TriangleFreeOn (R : V → V → Prop) (s : Subset) : Prop :=
  ∀ i j k : V, contains s i → contains s j → contains s k → R i j → R i k → R j k → False

def HasFamily (R : V → V → Prop) : Prop :=
  ∃ f : V → V → Colour, (∀ k i j : V, R i j → f k i ≠ f k j) ∧
    ∀ s : Subset, TriangleFreeOn R s → ∃ a b : V, ∀ k : V, k ≠ a → k ≠ b →
      ∃ t : Colour, ∀ v : V, contains s v → f k v ≠ t

theorem checked_family (E : Nat) (codes rows : Array Nat) (proper : Proper E codes)
    (checked : ∀ s : Subset, RowOK E codes s (rows[s.val]?.getD 0)) :
    HasFamily (fun i j => adjacent E i j = true) := by
  refine ⟨paint codes,proper,?_⟩
  intro s free
  let w := rows[s.val]?.getD 0
  have row : RowOK E codes s w := checked s
  unfold RowOK at row
  split at row
  · obtain ⟨x,y,z,xy,xz,yz⟩ := row
    exact False.elim (free _ _ _ x y z xy xz yz)
  · exact ⟨slot w 1,slot w 4,fun k h k' => ⟨missing w k,row k h k'⟩⟩

end W868.SevenFamily

#print axioms W868.SevenFamily.checked_family
