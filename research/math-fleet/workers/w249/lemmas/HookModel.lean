import OMAStatements.S_mo_270482

namespace TableauFleet

open OMA.S_mo_270482

abbrev Cell := ℕ × ℕ

def hookLength (s : Finset Cell) (c : Cell) : ℕ :=
  1 + (s.filter fun u => u.1 = c.1 ∧ c.2 < u.2).card +
    (s.filter fun u => u.2 = c.2 ∧ c.1 < u.1).card

def contentLength (k : ℕ) (c : Cell) : ℕ :=
  k + c.2 - c.1

def rotateCell (m n : ℕ) (c : Cell) : Cell :=
  (m - 1 - c.1, n - 1 - c.2)

def rotComplement (m n : ℕ) (s : Finset Cell) : Finset Cell :=
  ((rectangle m n) \ s).image (rotateCell m n)

def hookMultiset (s : Finset Cell) : Multiset ℕ :=
  s.val.map (hookLength s)

def contentMultiset (k : ℕ) (s : Finset Cell) : Multiset ℕ :=
  s.val.map (contentLength k)

abbrev HookTabloid (s : Finset Cell) := (c : ↥s) → Fin (hookLength s c.val)

abbrev ContentTabloid (k : ℕ) (s : Finset Cell) :=
  (c : ↥s) → Fin (contentLength k c.val)

abbrev Labeling (s : Finset Cell) := ↥s ≃ Fin s.card

theorem hookLength_pos (s : Finset Cell) (c : Cell) : 0 < hookLength s c := by
  unfold hookLength
  omega

end TableauFleet
