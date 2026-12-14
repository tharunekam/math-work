import PureNumericDefault

set_option maxRecDepth 100000

/-!
Structural composition for the exact inherited Erdős 1052 H3 row tables.
Session: sess-20261214-0606-b3e8.

This module performs no row search.  A caller supplies checked row theorems,
and the two length equalities ensure that no row or certificate is omitted.
The result is the original WitegRejectedCover.RowsClosed proposition.
-/

namespace E1052H3B3e8.IndexedRows

open WitegForest WitegNumericInstructions WitegRejectedCover

/-- A total lookup used only under the table-length bounds below. -/
def entry : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => entry xs i

/-- A conjunction of a fixed number of consecutive checked propositions. -/
def Block (P : Nat → Prop) (first : Nat) : Nat → Prop
  | 0 => True
  | count + 1 => P first ∧ Block P (first + 1) count

theorem block_each {P : Nat → Prop} {first count : Nat}
    (checked : Block P first count) : ∀ i, i < count → P (first + i) := by
  induction count generalizing first with
  | zero =>
    intro i hi
    omega
  | succ count ih =>
    intro i hi
    cases i with
    | zero =>
      simpa only [Nat.add_zero] using checked.1
    | succ i =>
      have later := ih checked.2 i (Nat.lt_of_succ_lt_succ hi)
      have index : first + (i + 1) = first + 1 + i := by omega
      rw [index]
      exact later

/-- Concatenate independently checked consecutive blocks without reevaluation. -/
theorem block_append {P : Nat → Prop} {first left right : Nat}
    (before : Block P first left)
    (after : Block P (first + left) right) :
    Block P first (left + right) := by
  induction left generalizing first with
  | zero =>
    simpa only [Nat.zero_add, Nat.add_zero] using after
  | succ left ih =>
    have shifted : Block P (first + 1 + left) right := by
      have index : first + (left + 1) = first + 1 + left := by omega
      rw [← index]
      exact after
    rw [Nat.succ_add]
    exact ⟨before.1, ih before.2 shifted⟩

def TestAt (mode : Mode) (ws cs : List Nat) (i : Nat) : Prop :=
  test mode (entry ws i) (entry cs i) = true

private theorem verify_of_each (mode : Mode) :
    ∀ ws cs : List Nat, ws.length = cs.length →
      (∀ i, i < ws.length → TestAt mode ws cs i) →
      verify mode ws cs = true := by
  intro ws
  induction ws with
  | nil =>
    intro cs lengths checked
    cases cs with
    | nil => rfl
    | cons c cs => simp at lengths
  | cons w ws ih =>
    intro cs lengths checked
    cases cs with
    | nil => simp at lengths
    | cons c cs =>
      have tailLengths : ws.length = cs.length := Nat.succ.inj lengths
      have first : test mode w c = true := checked 0 (Nat.zero_lt_succ _)
      have later : ∀ i, i < ws.length → TestAt mode ws cs i := by
        intro i hi
        exact checked (i + 1) (Nat.succ_lt_succ hi)
      simp only [verify, Bool.and_eq_true]
      exact ⟨first, ih cs tailLengths later⟩

theorem verify_of_block (mode : Mode) (ws cs : List Nat)
    (lengths : ws.length = cs.length)
    (checked : Block (TestAt mode ws cs) 0 ws.length) :
    verify mode ws cs = true := by
  apply verify_of_each mode ws cs lengths
  intro i hi
  simpa only [Nat.zero_add] using block_each checked i hi

theorem rowProofs_of_block (mode : Mode) (ws cs : List Nat)
    (lengths : ws.length = cs.length)
    (checked : Block (TestAt mode ws cs) 0 ws.length) :
    RowProofs mode ws :=
  rows mode ws cs (verify_of_block mode ws cs lengths checked)

/-- The conclusion is exactly the original RowsClosed, with both tables covered. -/
theorem rowsClosed_of_blocks
    (ordinaryLengths : ordinaryRows.length = ordinaryCells.length)
    (sixHoleLengths : sixHoleRows.length = sixHolesCells.length)
    (ordinary : Block (TestAt .ordinary ordinaryRows ordinaryCells) 0 ordinaryRows.length)
    (sixHoles : Block (TestAt .sixHoles sixHoleRows sixHolesCells) 0 sixHoleRows.length) :
    RowsClosed :=
  assemble
    (rowProofs_of_block .ordinary ordinaryRows ordinaryCells ordinaryLengths ordinary)
    (rowProofs_of_block .sixHoles sixHoleRows sixHolesCells sixHoleLengths sixHoles)

/-- The exact semantic target shared by the original and optimized row checkers. -/
def ClosedAt (mode : Mode) (ws : List Nat) (i : Nat) : Prop :=
  (searchMode (entry ws i) 53 mode).unresolved = 0

private theorem rowProofs_of_each (mode : Mode) :
    ∀ ws : List Nat, (∀ i, i < ws.length → ClosedAt mode ws i) →
      RowProofs mode ws := by
  intro ws
  induction ws with
  | nil =>
    intro checked
    exact True.intro
  | cons w ws ih =>
    intro checked
    have first : (searchMode w 53 mode).unresolved = 0 :=
      checked 0 (Nat.zero_lt_succ _)
    have later : ∀ i, i < ws.length → ClosedAt mode ws i := by
      intro i hi
      exact checked (i + 1) (Nat.succ_lt_succ hi)
    exact ⟨first, ih later⟩

/-- Consume semantic closures, including worklist/cache proofs, without replaying a test. -/
theorem rowProofs_of_semantic_block (mode : Mode) (ws : List Nat)
    (checked : Block (ClosedAt mode ws) 0 ws.length) :
    RowProofs mode ws := by
  apply rowProofs_of_each mode ws
  intro i hi
  simpa only [Nat.zero_add] using block_each checked i hi

theorem rowsClosed_of_semantic_blocks
    (ordinary : Block (ClosedAt .ordinary ordinaryRows) 0 ordinaryRows.length)
    (sixHoles : Block (ClosedAt .sixHoles sixHoleRows) 0 sixHoleRows.length) :
    RowsClosed :=
  assemble
    (rowProofs_of_semantic_block .ordinary ordinaryRows ordinary)
    (rowProofs_of_semantic_block .sixHoles sixHoleRows sixHoles)

end E1052H3B3e8.IndexedRows

#print axioms E1052H3B3e8.IndexedRows.block_each
#print axioms E1052H3B3e8.IndexedRows.block_append
#print axioms E1052H3B3e8.IndexedRows.verify_of_block
#print axioms E1052H3B3e8.IndexedRows.rowsClosed_of_blocks
#print axioms E1052H3B3e8.IndexedRows.rowsClosed_of_semantic_blocks
