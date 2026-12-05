import Common
namespace W40FixedRows
open W40PackedBoard

def addWhen (go : Bool) (b : Board) (l : Lit) (xs : Nat) := if go then put b l xs else b

theorem addWhen_good (go : Bool) {v : Nat → Bool} {r : Nat} {b : Board} {l : Lit} {xs : Nat}
    (hg : Good v r b) (forced : xs.testBit r = true → v l.1 = l.2) : Good v r (addWhen go b l xs) := by
  cases go with
  | false => exact hg
  | true => exact put_good hg forced

theorem false_col {v : Nat → Bool} {r : Nat} {b : Board} (hg : Good v r b) (x : Lit)
    (bit : (col b (neg x)).testBit r = true) : v x.1 ≠ x.2 := by
  have no := hg (neg x) bit
  change v x.1 = !x.2 at no
  intro yes
  rw [yes] at no
  cases x.2 <;> simp_all

def row1 (snap : Board) (mask directions : Nat) (x : Lit) : Board :=
  let r1 := addWhen (directions.testBit 0) snap x (mask)
  r1

theorem good1 {v : Nat → Bool} {r : Nat} (b : Board) (m dir : Nat) (x : Lit)
    (hg : Good v r b) (hc : modelsClause v [x]) : Good v r (row1 b m dir x) := by
  unfold row1
  dsimp only
  obtain ⟨lit,member,truth⟩ := hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  apply addWhen_good
  case forced =>
    intro bit
    simpa only [member] using truth
  exact hg

def row2 (snap : Board) (_mask directions : Nat) (x y : Lit) : Board :=
  let fx := col snap (neg x)
  let fy := col snap (neg y)
  let r1 := addWhen (directions.testBit 0) snap x (fy)
  let r2 := addWhen (directions.testBit 1) r1 y (fx)
  r2

theorem good2 {v : Nat → Bool} {r : Nat} (b : Board) (m dir : Nat) (x y : Lit)
    (hg : Good v r b) (hc : modelsClause v [x,y]) : Good v r (row2 b m dir x y) := by
  unfold row2
  dsimp only
  obtain ⟨lit,member,truth⟩ := hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  apply addWhen_good
  case forced =>
    intro bit
    rcases member with rfl | rfl
    · exact False.elim ((false_col hg lit bit) truth)
    · exact truth
  apply addWhen_good
  case forced =>
    intro bit
    rcases member with rfl | rfl
    · exact truth
    · exact False.elim ((false_col hg lit bit) truth)
  exact hg

def row3 (snap : Board) (_mask directions : Nat) (x y z : Lit) : Board :=
  let fx := col snap (neg x)
  let fy := col snap (neg y)
  let fz := col snap (neg z)
  let r1 := addWhen (directions.testBit 0) snap x (fy &&& fz)
  let r2 := addWhen (directions.testBit 1) r1 y (fx &&& fz)
  let r3 := addWhen (directions.testBit 2) r2 z (fx &&& fy)
  r3

theorem good3 {v : Nat → Bool} {r : Nat} (b : Board) (m dir : Nat) (x y z : Lit)
    (hg : Good v r b) (hc : modelsClause v [x,y,z]) : Good v r (row3 b m dir x y z) := by
  unfold row3
  dsimp only
  obtain ⟨lit,member,truth⟩ := hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  apply addWhen_good
  case forced =>
    intro bit
    simp only [Nat.testBit_and,Bool.and_eq_true] at bit
    rcases member with rfl | rfl | rfl
    · exact False.elim ((false_col hg lit bit.1) truth)
    · exact False.elim ((false_col hg lit bit.2) truth)
    · exact truth
  apply addWhen_good
  case forced =>
    intro bit
    simp only [Nat.testBit_and,Bool.and_eq_true] at bit
    rcases member with rfl | rfl | rfl
    · exact False.elim ((false_col hg lit bit.1) truth)
    · exact truth
    · exact False.elim ((false_col hg lit bit.2) truth)
  apply addWhen_good
  case forced =>
    intro bit
    simp only [Nat.testBit_and,Bool.and_eq_true] at bit
    rcases member with rfl | rfl | rfl
    · exact truth
    · exact False.elim ((false_col hg lit bit.1) truth)
    · exact False.elim ((false_col hg lit bit.2) truth)
  exact hg

def row4 (snap : Board) (_mask directions : Nat) (x y z w : Lit) : Board :=
  let fx := col snap (neg x)
  let fy := col snap (neg y)
  let fz := col snap (neg z)
  let fw := col snap (neg w)
  let r1 := addWhen (directions.testBit 0) snap x (fy &&& fz &&& fw)
  let r2 := addWhen (directions.testBit 1) r1 y (fx &&& fz &&& fw)
  let r3 := addWhen (directions.testBit 2) r2 z (fx &&& fy &&& fw)
  let r4 := addWhen (directions.testBit 3) r3 w (fx &&& fy &&& fz)
  r4

theorem good4 {v : Nat → Bool} {r : Nat} (b : Board) (m dir : Nat) (x y z w : Lit)
    (hg : Good v r b) (hc : modelsClause v [x,y,z,w]) : Good v r (row4 b m dir x y z w) := by
  unfold row4
  dsimp only
  obtain ⟨lit,member,truth⟩ := hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  apply addWhen_good
  case forced =>
    intro bit
    simp only [Nat.testBit_and,Bool.and_eq_true] at bit
    rcases member with rfl | rfl | rfl | rfl
    · exact False.elim ((false_col hg lit bit.1.1) truth)
    · exact False.elim ((false_col hg lit bit.1.2) truth)
    · exact False.elim ((false_col hg lit bit.2) truth)
    · exact truth
  apply addWhen_good
  case forced =>
    intro bit
    simp only [Nat.testBit_and,Bool.and_eq_true] at bit
    rcases member with rfl | rfl | rfl | rfl
    · exact False.elim ((false_col hg lit bit.1.1) truth)
    · exact False.elim ((false_col hg lit bit.1.2) truth)
    · exact truth
    · exact False.elim ((false_col hg lit bit.2) truth)
  apply addWhen_good
  case forced =>
    intro bit
    simp only [Nat.testBit_and,Bool.and_eq_true] at bit
    rcases member with rfl | rfl | rfl | rfl
    · exact False.elim ((false_col hg lit bit.1.1) truth)
    · exact truth
    · exact False.elim ((false_col hg lit bit.1.2) truth)
    · exact False.elim ((false_col hg lit bit.2) truth)
  apply addWhen_good
  case forced =>
    intro bit
    simp only [Nat.testBit_and,Bool.and_eq_true] at bit
    rcases member with rfl | rfl | rfl | rfl
    · exact truth
    · exact False.elim ((false_col hg lit bit.1.1) truth)
    · exact False.elim ((false_col hg lit bit.1.2) truth)
    · exact False.elim ((false_col hg lit bit.2) truth)
  exact hg

def runRow (b : Board) (m d : Nat) : List Lit → Board
  | [x] => row1 b m d x
  | [x,y] => row2 b m d x y
  | [x,y,z] => row3 b m d x y z
  | [x,y,z,w] => row4 b m d x y z w
  | _ => b

theorem runRow_good {v : Nat → Bool} {r : Nat} (b : Board) (mask dir : Nat) (rs : List Lit)
    (good : Good v r b) (modeled : modelsClause v rs) : Good v r (runRow b mask dir rs) := by
  unfold runRow
  split
  next => exact good1 b mask dir _ good modeled
  next => exact good2 b mask dir _ _ good modeled
  next => exact good3 b mask dir _ _ _ good modeled
  next => exact good4 b mask dir _ _ _ _ good modeled
  next => exact good
end W40FixedRows
#print axioms W40FixedRows.runRow_good
