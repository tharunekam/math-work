import PV
namespace W40PackedValidate
open W40Data W40Cases W40Coloring W40Direct W40Range W40PackedBoard

theorem every {n i : Nat} (h : range n i = true) :
    ∀ j, i ≤ j → j < i+n → validRow j = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j lo hi
    by_cases he : j = i
    · simpa [he] using ha
    · exact ih hb j (by omega) (by omega)

theorem case_checked {i : Nat} (hv : allCases i = true) (a b : Bool)
    (ha : (get cases 4 i).testBit (W40DirectCase.caseIndex a b) = true) :
    W40PackedDirect.rowValid (unitsFor a b) (W40PackedInfer.geometry (get wires 48 i))
      (get wires 48 i) = true := by
  simp only [allCases, Bool.and_eq_true] at hv
  cases a <;> cases b
  · simpa [validCase, ha] using hv.2
  · simpa [validCase, ha] using hv.1.2
  · simpa [validCase, ha] using hv.1.1.2
  · simpa [validCase, ha] using hv.1.1.1

theorem soundAt {i : Nat} (a b : Bool) (hv : validRow i = true)
    (ha : (get cases 4 i).testBit (W40DirectCase.caseIndex a b) = true)
    {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : W40Rules.UnitsHold h (unitsFor a b)) :
    modelsClause (W40PackedDirect.valuation h) (wireClause (get wires 48 i)) := by
  unfold validRow at hv
  dsimp only at hv
  split at hv
  · exact W40PackedDirect.row_sound hp hn hu (case_checked hv a b ha)
  · exact W40PackedDirect.row_sound (units := []) hp hn (by intro u h; simp at h) hv

def rows (a b : Bool) (i : Nat) : Option (List Lit) :=
  if i < count ∧ (get cases 4 i).testBit (W40DirectCase.caseIndex a b) = true then
    some (wireClause (get wires 48 i))
  else none

theorem rows_sound (ok : range count 0 = true) (a b : Bool) (h : Coloring) (hp : Packet h)
    (hn : ¬ Outcome h) (hu : W40Rules.UnitsHold h (unitsFor a b)) :
    Models (rows a b) (W40PackedDirect.valuation h) := by
  intro i c he
  unfold rows at he
  split at he
  next hmem =>
    cases he
    exact soundAt a b (every ok i (Nat.zero_le i) (by simpa using hmem.1)) hmem.2 hp hn hu
  next => cases he
end W40PackedValidate
#print axioms W40PackedValidate.rows_sound
