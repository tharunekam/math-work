import BranchCheck

namespace W40ProgramSearch
open W40Coloring W40Rules W40Reflection W40PairCheck W40PairMask W40BranchProgram

abbrev Encoded := Nat × Nat

def encodeRow (i : Nat) : Encoded :=
  match row i with
  | none => (i,0)
  | some c => (i,c.foldl mark 0)

structure State where
  excluded : Nat
  used : List Nat := []
  conflict : Option Nat := none

def visit (s : State) (r : Encoded) : State :=
  if r.2 = 0 then s else
    let free := r.2 ^^^ (r.2 &&& s.excluded)
    if free = 0 then {s with conflict := some r.1}
    else if free &&& (free-1) = 0 then
      let forbidden := free.log2 ^^^ 1
      if s.excluded.testBit forbidden then s else
        {s with excluded := s.excluded ||| (1 <<< forbidden), used := r.1::s.used}
    else s

def scan : List Encoded → State → State
  | [], s => s
  | r::rs,s =>
    let next := visit s r
    if next.conflict.isSome then next else scan rs next

def rounds (rows : List Encoded) : Nat → State → State
  | 0,s => s
  | n+1,s =>
    let next := scan rows s
    if next.conflict.isSome || next.excluded = s.excluded then next else rounds rows n next

inductive Plan where
  | leaf
  | split (pivot : Lit) (yes no : Plan)

def infer (rows : List Encoded) (s : Nat) : Plan → Option Program
  | .leaf =>
    let next := rounds rows 24 ⟨s,[],none⟩
    next.conflict.map fun i => .leaf next.used.reverse i
  | .split p yes no => do
    let next := rounds rows 1 ⟨s,[],none⟩
    if let some c := next.conflict then return .leaf next.used.reverse c
    let y ← infer rows (mark next.excluded (p.1,!p.2)) yes
    let n ← infer rows (mark next.excluded p) no
    return .split next.used.reverse p y n

def result (p q : Cube) (ids : List Nat) (t : Plan) : Option Program :=
  let given := p.map statement ++ q.map turned
  let excluded := given.foldl (fun m l => mark m (l.1,!l.2)) 0
  infer (ids.map encodeRow) excluded t

def accepts (p q : Cube) (ids : List Nat) (tree : Plan) : Bool :=
  match result p q ids tree with
  | none => false
  | some t => W40BranchProgram.check p q t

theorem target {p q : Cube} {ids : List Nat} {t : Plan} (ok : accepts p q ids t = true)
    {h : Coloring} (hl : Holds h p) (hr : Holds (mirror h) q) : Target h := by
  cases he : result p q ids t with
  | none => simp [accepts,he] at ok
  | some program =>
    exact W40BranchProgram.target (t:=program) (by simpa only [accepts,he] using ok) hl hr

end W40ProgramSearch
#print axioms W40ProgramSearch.target
