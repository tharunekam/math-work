import PackedDecision

/-! Binary case splits with direct resolution leaves for the Erdős 107 sign table.
A leaf uses the original selected rows, the fixed fourteen signs, and the signed
decisions in order from the root of its own branch. -/

namespace E107.DirectTree
open Fleet107 E107.PackedUnitCases E107.PackedDecision

abbrev Path := List (Nat × Bool)

inductive Tree where
  | leaf (parents : List Nat)
  | split (pivot : Nat) (yes no : Tree)

/-- Missing branch entries denote tautologies, so every numeric index is safe. -/
def pathUnit : Path → Nat → Clause
  | [], _ => taut
  | (p, b) :: _, 0 => signedUnit p b
  | _ :: rest, i+1 => pathUnit rest i

def row (word : Nat) (path : Path) (r : Nat) : Clause :=
  if r < 9552 then dbAt word r else pathUnit path (r - 9552)

def result (word : Nat) (path : Path) : List Nat → Clause
  | [] => taut
  | r :: rs => resolveTail (row word path) (row word path r) rs

def Tree.Valid : Tree → Nat → Path → Prop
  | .leaf ps, word, path => result word path ps = empty
  | .split p yes no, word, path =>
    yes.Valid word (path ++ [(p, true)]) ∧ no.Valid word (path ++ [(p, false)])

def Agrees (v : Nat → Bool) (path : Path) : Prop :=
  ∀ e ∈ path, v e.1 = e.2

private theorem unit_holds (v : Nat → Bool) (p : Nat) (b : Bool) (eq : v p = b) :
    (signedUnit p b).Holds v := by
  cases b with
  | false => exact ⟨p, Or.inr ⟨by simp [signedUnit], eq⟩⟩
  | true => exact ⟨p, Or.inl ⟨by simp [signedUnit], eq⟩⟩

private theorem path_holds (v : Nat → Bool) (path : Path) (ok : Agrees v path) (r : Nat) :
    (pathUnit path r).Holds v := by
  induction path generalizing r with
  | nil => exact holds_taut v
  | cons e rest ih =>
    rcases e with ⟨p,b⟩
    cases r with
    | zero => exact unit_holds v p b (ok (p,b) (by simp))
    | succ r => exact ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) r

private theorem row_holds (word : Nat) (v : Nat → Bool)
    (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j)
    (path : Path) (ok : Agrees v path) (r : Nat) : (row word path r).Holds v := by
  unfold row
  split
  · unfold dbAt
    split
    · exact base r (by assumption)
    · split
      · exact unit_holds v _ _ (bits _ (by assumption))
      · exact holds_taut v
  · exact path_holds v path ok _

private theorem tail_holds (v : Nat → Bool) (get : Nat → Clause)
    (all : ∀ i, (get i).Holds v) (rs : List Nat) (c : Clause) (hc : c.Holds v) :
    (resolveTail get c rs).Holds v := by
  induction rs generalizing c with
  | nil => exact hc
  | cons i rs ih => exact ih _ (Clause.holds_resolve hc (all i))

private theorem extend {v : Nat → Bool} {path : Path} (ok : Agrees v path)
    (p : Nat) (b : Bool) (eq : v p = b) : Agrees v (path ++ [(p,b)]) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ok e h
  · have same : e = (p,b) := by simpa using h
    exact same ▸ eq

theorem Tree.refutes (t : Tree) (word : Nat) (path : Path) (cert : t.Valid word path)
    (v : Nat → Bool) (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j) (ok : Agrees v path) : False := by
  induction t generalizing path with
  | leaf ps =>
    have rows := row_holds word v base bits path ok
    have h : (result word path ps).Holds v := by
      cases ps with
      | nil => exact holds_taut v
      | cons r rs => exact tail_holds v _ rows rs _ (rows r)
    exact no_empty ((show result word path ps = empty from cert) ▸ h)
  | split p yes no iy ino =>
    cases eq : v p with
    | false => exact ino _ cert.2 (extend ok p false eq)
    | true => exact iy _ cert.1 (extend ok p true eq)

theorem refute (word : Nat) (t : Tree) (cert : t.Valid word [])
    (v : Nat → Bool) (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j) : False :=
  t.refutes word [] cert v base bits (by intro e he; cases he)

end E107.DirectTree
