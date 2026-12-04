import PCheck

namespace W40Range
open W40PackedBoard
abbrev DB := Nat → Option (List Lit)
def Models (db : DB) (v : Nat → Bool) : Prop :=
  ∀ i c, db i = some c → modelsClause v c

def pass (db : DB) (u : Nat) : Nat → Nat → Board → Board
  | 0, _, a => a
  | n+1, i, a =>
    let state := match db i with
      | none => a
      | some c => visit a u [] c a
    pass db u n (i+1) state

theorem pass_good {db : DB} {v : Nat → Bool} {r u : Nat} (hf : Models db v)
    (n i : Nat) (a : Board) (hg : Good v r a) : Good v r (pass db u n i a) := by
  induction n generalizing i a with
  | zero => exact hg
  | succ n ih =>
    simp only [pass]
    apply ih
    cases he : db i with
    | none => exact hg
    | some c => exact visit_good (u := u) hg [] c a hg (hf i c he)

def iterate (db : DB) (limit u : Nat) : Nat → Board → Board
  | 0, a => a
  | n+1, a => iterate db limit u n (pass db u limit 0 a)

theorem iterate_good {db : DB} {v : Nat → Bool} {r u : Nat} (hf : Models db v)
    (limit n : Nat) (a : Board) (hg : Good v r a) : Good v r (iterate db limit u n a) := by
  induction n generalizing a with
  | zero => exact hg
  | succ n ih => exact ih _ (pass_good hf _ _ _ hg)

def verify (db : DB) (tree : Tree) (limit rounds : Nat) : Bool :=
  let u := 2^tree.count-1
  (conflicts (iterate db limit u rounds (seed tree 1040)) 1040 &&& u) == u

theorem refuted {db : DB} {t : Tree} {limit rounds : Nat}
    (verified : verify db t limit rounds = true) (v : Nat → Bool) (hf : Models db v) : False := by
  let u := 2^t.count-1
  let a := iterate db limit u rounds (seed t 1040)
  have hg : Good v (t.row v) a := iterate_good hf limit rounds _ (seed_good t 1040 v)
  have h0 := conflicts_clear hg 1040
  have h1 : u.testBit (t.row v) = true := by simpa [u] using t.row_lt v
  have he : (conflicts a 1040 &&& u) = u := by
    simpa only [verify, a, u, beq_iff_eq] using verified
  have hbit := congrArg (fun s : Nat => s.testBit (t.row v)) he
  simp [Nat.testBit_and, h0, h1] at hbit
end W40Range
#print axioms W40Range.refuted
