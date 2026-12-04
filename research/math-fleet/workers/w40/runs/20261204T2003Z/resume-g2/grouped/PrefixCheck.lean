import RangeCheck

namespace W40Prefix
open W40PackedBoard W40Range

abbrev Prefix := List Lit
def Extends (v : Nat → Bool) (path : Prefix) : Prop := ∀ l ∈ path, v l.1 = l.2

def seedPrefix (u : Nat) : Prefix → Board → Board
  | [], a => a
  | l :: ls, a => seedPrefix u ls (put a l u)

theorem seedPrefix_good {v : Nat → Bool} {r u : Nat} (path : Prefix) (a : Board)
    (hp : Extends v path) (hg : Good v r a) : Good v r (seedPrefix u path a) := by
  induction path generalizing a with
  | nil => exact hg
  | cons l ls ih =>
    apply ih _
    · intro x hx
      exact hp x (List.mem_cons_of_mem l hx)
    · exact put_good hg (fun _ => hp l List.mem_cons_self)

def subcheck (db : DB) (limit rounds : Nat) (path : Prefix) (t : Tree) : Bool :=
  let u := 2^t.count-1
  let a := seedPrefix u path (seed t 1040)
  (conflicts (iterate db limit u rounds a) 1040 &&& u) == u

theorem refutes {db : DB} {t : Tree} {path : Prefix} {limit rounds : Nat}
    (passed : subcheck db limit rounds path t = true)
    (v : Nat → Bool) (hf : Models db v) (hp : Extends v path) : False := by
  let u := 2^t.count-1
  let a := iterate db limit u rounds (seedPrefix u path (seed t 1040))
  have hg : Good v (t.row v) a :=
    iterate_good hf _ _ _ (seedPrefix_good path _ hp (seed_good t 1040 v))
  have h0 := conflicts_clear hg 1040
  have h1 : u.testBit (t.row v) = true := by simpa [u] using t.row_lt v
  have he : conflicts a 1040 &&& u = u := by
    simpa only [subcheck, a, u, beq_iff_eq] using passed
  have hb := congrArg (fun s : Nat => s.testBit (t.row v)) he
  simp [Nat.testBit_and, h0, h1] at hb

def Closed (db : DB) (path : Prefix) : Prop :=
  ∀ v, Models db v → Extends v path → False

theorem branch {db : DB} {path : Prefix} (k : Nat)
    (yes : Closed db ((k,true) :: path)) (no : Closed db ((k,false) :: path)) : Closed db path := by
  intro v hf hp
  have ext : Extends v ((k,v k)::path) := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | ht
    · rfl
    · exact hp l ht
  cases he : v k with
  | false => exact no v hf (by simpa [he] using ext)
  | true => exact yes v hf (by simpa [he] using ext)

theorem empty {db : DB} (closed : Closed db []) (v : Nat → Bool) (hf : Models db v) : False :=
  closed v hf (by intro x h; cases h)

end W40Prefix
#print axioms W40Prefix.refutes
#print axioms W40Prefix.branch
