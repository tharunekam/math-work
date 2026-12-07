inductive Shelf where
  | leaf (rows : List (Nat × AffineCover.Certificate))
  | fork (pivot : Nat) (low high : Shelf)

def SafeShelf : Shelf → Prop
  | .leaf rows => Family rows
  | .fork _ a b => SafeShelf a ∧ SafeShelf b

def covers (w : Nat) : Shelf → Bool
  | .leaf rows => rows.any (fun r => r.1 == w)
  | .fork cut a b => if w ≤ cut then covers w a else covers w b

theorem shelf_sound (w : Nat) : ∀ shelf : Shelf, SafeShelf shelf → covers w shelf = true → Continuation w
  | .leaf rows, safe, pass => by
    obtain ⟨r, mem, eq⟩ := List.any_eq_true.mp pass
    have same : r.1 = w := beq_iff_eq.mp eq
    exact same ▸ safe r mem
  | .fork cut low high, safe, pass => by
    by_cases left : w ≤ cut
    · exact shelf_sound w low safe.1 (by simpa only [covers, if_pos left] using pass)
    · exact shelf_sound w high safe.2 (by simpa only [covers, if_neg left] using pass)
