module
prelude
public import W868Draft.NineCatalogueRows

@[expose] public section
namespace W868.NineCatalogue

open W868.SevenFamily

def rawVertex (w pos : Nat) : Nat := (w >>> (4*pos+2)) % 16

def rawAdjacent (E i j : Nat) : Bool := i != j && E.testBit (pairIndex i j)

def TerminalValid (allowThree : Bool) (n old w : Nat) : Prop :=
  if w % 4 = 0 then
    let a := rawVertex w 0
    let b := rawVertex w 1
    let c := rawVertex w 2
    a < n ∧ b < n ∧ c < n ∧ rawAdjacent old a b = true ∧
      rawAdjacent old a c = true ∧ rawAdjacent old b c = true
  else
    allowThree = true ∧ ∀ i j : Fin n, bits old i j = true →
      rowColour n w i.castSucc ≠ rowColour n w j.castSucc

def TerminalFits (n m w : Nat) : Prop :=
  if w % 4 = 0 then
    m.testBit (rawVertex w 0) = true ∧ m.testBit (rawVertex w 1) = true ∧
      m.testBit (rawVertex w 2) = true
  else
    ∀ i : Fin n, m.testBit i.val = true → rowColour n w i.castSucc ≠ rowColour n w (Fin.last n)

instance (allowThree : Bool) (n old w : Nat) : Decidable (TerminalValid allowThree n old w) := by
  unfold TerminalValid
  split <;> infer_instance

instance (n m w : Nat) : Decidable (TerminalFits n m w) := by
  unfold TerminalFits
  split <;> infer_instance

theorem terminal_result {allowThree : Bool} {n old m w : Nat}
    (valid : TerminalValid allowThree n old w) (fits : TerminalFits n m w) :
    HasFour (extension n old m) ∨ (allowThree = true ∧ ThreeColourable (extension n old m)) := by
  unfold TerminalValid at valid
  unfold TerminalFits at fits
  by_cases tag : w % 4 = 0
  · simp [tag] at valid fits
    obtain ⟨ha,hb,hc,ab,ac,bc⟩ := valid
    let a : Fin n := ⟨rawVertex w 0,ha⟩
    let b : Fin n := ⟨rawVertex w 1,hb⟩
    let c : Fin n := ⟨rawVertex w 2,hc⟩
    refine Or.inl ⟨a.castSucc,b.castSucc,c.castSucc,Fin.last n,?_,?_,?_,?_,?_,?_⟩
    · simpa [extension,a,b,bits,rawAdjacent,Nat.ne_of_lt ha,Nat.ne_of_lt hb] using ab
    · simpa [extension,a,c,bits,rawAdjacent,Nat.ne_of_lt ha,Nat.ne_of_lt hc] using ac
    · simpa [extension,a,Nat.ne_of_lt ha] using fits.1
    · simpa [extension,b,c,bits,rawAdjacent,Nat.ne_of_lt hb,Nat.ne_of_lt hc] using bc
    · simpa [extension,b,Nat.ne_of_lt hb] using fits.2.1
    · simpa [extension,c,Nat.ne_of_lt hc] using fits.2.2
  · simp [tag] at valid fits
    refine Or.inr ⟨valid.1,rowColour n w,?_⟩
    intro x y edge
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simp [extension] at edge
      | cast j =>
        have touch : m.testBit j.val = true := by
          simpa [extension,Nat.ne_of_lt j.isLt] using edge
        exact Ne.symm (fits j touch)
    | cast i =>
      induction y using Fin.lastCases with
      | last =>
        apply fits i
        simpa [extension,Nat.ne_of_lt i.isLt] using edge
      | cast j =>
        apply valid.2 i j
        have comparison : (i.castSucc != j.castSucc) = (i != j) :=
          Bool.eq_iff_iff.mpr
            (bne_iff_ne.trans ((not_congr Fin.castSucc_inj).trans bne_iff_ne.symm))
        simpa [extension,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,bits,comparison] using edge

def FastRowOK (n old m last terminalLast : Nat) (next : Fin (last+1) → Nat)
    (terminals : Fin (terminalLast+1) → Nat) (w : Nat) : Prop :=
  if w % 4 = 0 then TerminalFits n m (terminals (rowTarget terminalLast w))
  else PermutationOK n old m (next (rowTarget last w)) (rowPermutation w) (rowInverse w)

instance (n old m last terminalLast : Nat) (next : Fin (last+1) → Nat)
    (terminals : Fin (terminalLast+1) → Nat) (w : Nat) :
    Decidable (FastRowOK n old m last terminalLast next terminals w) := by
  unfold FastRowOK
  split <;> infer_instance

theorem checked_fast_row {allowThree : Bool} {n old m last terminalLast : Nat}
    {next : Fin (last+1) → Nat} {terminals : Fin (terminalLast+1) → Nat} {w : Nat}
    (valid : ∀ t, TerminalValid allowThree n old (terminals t))
    (ok : FastRowOK n old m last terminalLast next terminals w) :
    HasFour (extension n old m) ∨ (allowThree = true ∧ ThreeColourable (extension n old m)) ∨
      ∃ j, Represents (bits (next j)) (extension n old m) := by
  unfold FastRowOK at ok
  split at ok
  · rcases terminal_result (valid _) ok with four | three
    · exact Or.inl four
    · exact Or.inr (Or.inl three)
  · exact Or.inr (Or.inr ⟨rowTarget last w,checked_permutation ok⟩)

end W868.NineCatalogue

#print axioms W868.NineCatalogue.terminal_result
#print axioms W868.NineCatalogue.checked_fast_row
