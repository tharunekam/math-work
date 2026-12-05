import NumericSearch

namespace W40OccurrenceQueue
open W40Atoms W40Rules W40Coloring W40Reflection W40PairCheck W40BranchProgram
open W40ProgramSearch (Encoded)

structure Database where
  occurrences : Array (List Encoded)
  units : List Encoded

def lowest (w : Nat) := (w ^^^ (w &&& (w-1))).log2

def indexBits (r : Encoded) : Nat → Nat → Array (List Encoded) → Array (List Encoded)
  | 0,_,pages => pages
  | fuel+1,w,pages =>
    if w = 0 then pages else
      let p := lowest w
      let next := pages.modify p (fun rs => r::rs)
      indexBits r fuel (w &&& (w-1)) next

def insert (db : Database) (r : Encoded) : Database :=
  let w := r.2
  { occurrences := indexBits r 4 w db.occurrences
    units := if w != 0 && w &&& (w-1) == 0 then r::db.units else db.units }

def build (ids : List Nat) : Database :=
  ids.foldl (fun d i => insert d (i,W40NumericSearch.smallMask i)) ⟨Array.replicate 2080 [],[]⟩

structure Work where
  excluded : Nat
  pending : List Nat := []
  used : List Nat := []
  conflict : Option Nat := none

def blockBit (s : Work) (b : Nat) : Work :=
  if s.excluded.testBit b then s
  else {s with excluded := s.excluded ||| (1 <<< b),pending := b::s.pending}

def visit (s : Work) (r : Encoded) : Work :=
  let mask := r.2
  let free := mask ^^^ (mask &&& s.excluded)
  if free = 0 then {s with conflict := some r.1}
  else if free &&& (free-1) = 0 then
    let forbidden := free.log2 ^^^ 1
    if s.excluded.testBit forbidden then s
    else { (blockBit s forbidden) with used := r.1::s.used }
  else s

def scan : List Encoded → Work → Work
  | [],s => s
  | r::rs,s =>
    let next := visit s r
    if next.conflict.isSome then next else scan rs next

def drain (db : Database) : Nat → Work → Work
  | 0,s => s
  | fuel+1,s =>
    match s.conflict, s.pending with
    | none, b::bs =>
      let next := scan ((db.occurrences[b]?).getD []) {s with pending := bs}
      drain db fuel next
    | _, _ => s

def literalBit (p : Lit) := 2*W40NumericSearch.dense p.1 + p.2.toNat

def infer (db : Database) (work : Work) : W40ProgramSearch.Plan → Option Program
  | .leaf =>
    let s := drain db 2081 work
    s.conflict.map fun i => .leaf s.used.reverse i
  | .split p yes no => do
    let s := drain db 2081 work
    if let some c := s.conflict then return .leaf s.used.reverse c
    let w : Work := {excluded:=s.excluded}
    let y ← infer db (blockBit w (literalBit (p.1,!p.2))) yes
    let n ← infer db (blockBit w (literalBit p)) no
    return .split s.used.reverse p y n

def result (p q : Cube) (ids : List Nat) (plan : W40ProgramSearch.Plan) : Option Program :=
  let db := build ids
  let assumptions := p.map statement ++ q.map turned
  let start := assumptions.foldl (fun s l => blockBit s (literalBit (l.1,!l.2))) ⟨0,[],[],none⟩
  infer db (scan db.units start) plan

def accepts (p q : Cube) (ids : List Nat) (plan : W40ProgramSearch.Plan) : Bool :=
  match result p q ids plan with
  | none => false
  | some proof => W40BranchProgram.check p q proof

theorem target {p q : Cube} {ids : List Nat} {plan : W40ProgramSearch.Plan} (ok : accepts p q ids plan = true) {h : Coloring}
    (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  cases hr : result p q ids plan with
  | none => simp [accepts,hr] at ok
  | some proof => exact W40BranchProgram.target (t:=proof) (by simpa only [accepts,hr] using ok) hp hq

end W40OccurrenceQueue
#print axioms W40OccurrenceQueue.target
