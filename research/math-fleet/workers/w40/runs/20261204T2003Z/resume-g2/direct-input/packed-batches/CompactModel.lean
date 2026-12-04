import PV
import CompactTable
namespace W40CompactValidate
open W40CompactData W40Cases

def validCase (i : Nat) (a b : Bool) : Bool :=
  let w := wire i
  !(member i) (W40DirectCase.caseIndex a b) ||
     W40PackedDirect.rowValid (unitsFor a b) (W40PackedInfer.geometry w) w

def allCases (i : Nat) :=
  validCase i true true && validCase i true false && validCase i false true && validCase i false false

def validRow (i : Nat) : Bool :=
  let w := wire i
  let g := W40PackedInfer.geometry w
  if (g % 16) = 9 then allCases i else W40PackedDirect.rowValid [] g w

def range (n i : Nat) : Bool :=
  match n with
  | 0 => true
  | k+1 => validRow i && range k (i+1)

theorem joined (n m i : Nat) (left : range n i = true) (right : range m (i+n) = true) :
    range (n+m) i = true := by
  induction n generalizing i with
  | zero => simpa using right
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp left
    rw [Nat.succ_add]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨h.1, ih (i+1) h.2 ?_⟩
    have hi : (i+1)+n = i+(n+1) := by omega
    simpa only [hi] using right

theorem halves {n i : Nat} (lo : range (n/2) i = true)
    (hi : range (n-n/2) (i+n/2) = true) : range n i = true := by
  have ht : n/2 + (n-n/2) = n := by omega
  simpa only [ht] using joined (n/2) (n-n/2) i lo hi

open W40CompactData W40Cases W40Coloring W40Direct W40Range W40PackedBoard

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
    (ha : (member i) (W40DirectCase.caseIndex a b) = true) :
    W40PackedDirect.rowValid (unitsFor a b) (W40PackedInfer.geometry (wire i))
      (wire i) = true := by
  simp only [allCases, Bool.and_eq_true] at hv
  cases a <;> cases b
  · simpa [validCase, ha] using hv.2
  · simpa [validCase, ha] using hv.1.2
  · simpa [validCase, ha] using hv.1.1.2
  · simpa [validCase, ha] using hv.1.1.1

theorem soundAt {i : Nat} (a b : Bool) (hv : validRow i = true)
    (ha : (member i) (W40DirectCase.caseIndex a b) = true)
    {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : W40Rules.UnitsHold h (unitsFor a b)) :
    modelsClause (W40PackedDirect.valuation h) (wireClause (wire i)) := by
  unfold validRow at hv
  dsimp only at hv
  split at hv
  · exact W40PackedDirect.row_sound hp hn hu (case_checked hv a b ha)
  · exact W40PackedDirect.row_sound (units := []) hp hn (by intro u h; simp at h) hv

def rows (a b : Bool) (i : Nat) : Option (List Lit) :=
  if i < count ∧ (member i) (W40DirectCase.caseIndex a b) = true then
    some (wireClause (wire i))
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
end W40CompactValidate
