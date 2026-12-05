import InferProgram

namespace W40NumericSearch
open W40Atoms W40Rules W40Coloring W40Reflection W40PairCheck W40PairMask W40BranchProgram W40ProgramSearch

def tripleRank (a b c : Nat) :=
  560 - (16-a)*(15-a)*(14-a)/6 + ((15-a)*(14-a)/2 - (16-b)*(15-b)/2) + (c-b-1)

def pairRank (a b : Nat) := a*(31-a)/2+(b-a-1)

def aux (a b slot : Nat) := 560+4*pairRank a b+slot

def dense : Atom → Nat
  | .inl (a,b,c) => tripleRank a.val b.val c.val
  | .inr (k,a,b) => aux a.val b.val (match k.val with | 3 => 0 | 2 => 1 | 1 => 2 | 4 => 3 | _ => 0)

def bit (v s : Nat) := 1 <<< (2*v+s)

def smallMask (i : Nat) : Nat :=
  let r := W40Ordinal.ruleAt true true i
  let a := (r >>> 4) &&& 15
  let b := (r >>> 8) &&& 15
  let c := (r >>> 12) &&& 15
  let d := (r >>> 16) &&& 15
  let e := (r >>> 20) &&& 15
  let f := (r >>> 24) &&& 15
  let flag := (r >>> 28) &&& 15
  let abc := tripleRank a b c
  match r &&& 15 with
  | 0 =>
    let abc' := tripleRank a b d
    let acd := tripleRank a c d
    let bcd := tripleRank b c d
    let s := (flag >>> 2) &&& 1
    let t := 1-s
    match flag &&& 3 with
    | 0 => bit abc t ||| bit abc' s ||| bit acd t
    | 1 => bit abc t ||| bit abc' s ||| bit bcd t
    | 2 => bit abc t ||| bit acd s ||| bit bcd t
    | _ => bit abc' t ||| bit acd s ||| bit bcd t
  | 1 => bit abc 0 ||| bit (tripleRank b c d) 0 ||| bit (tripleRank c d e) 0
  | 2 => bit abc 1 ||| bit (tripleRank b c d) 1 ||| bit (tripleRank c d e) 1 ||| bit (tripleRank d e f) 1
  | 3 => bit abc 0 ||| bit (aux a c 2) 1
  | 4 => bit abc 0 ||| bit (tripleRank b c d) 0 ||| bit (aux a d 0) 1
  | 5 => bit abc 1 ||| bit (tripleRank b c d) 1 ||| bit (aux a d 1) 1
  | 6 => bit abc 1 ||| bit (tripleRank b c d) 1 ||| bit (tripleRank c d e) 1 ||| bit (aux a e 3) 1
  | 7 => bit (aux a b 0) 0 ||| bit (aux a b 1) 0
  | 8 => bit (aux a b 2) 0 ||| bit (aux a b 3) 0
  | 9 => bit abc (flag &&& 1)
  | _ => 0

def block (m : Nat) (l : Lit) := m ||| bit (dense l.1) l.2.toNat

def infer (rows : List Encoded) (s : Nat) : W40ProgramSearch.Plan → Option Program
  | .leaf =>
    let next := rounds rows 24 ⟨s,[],none⟩
    next.conflict.map fun i => .leaf next.used.reverse i
  | .split p yes no => do
    let next := rounds rows 1 ⟨s,[],none⟩
    if let some c := next.conflict then return .leaf next.used.reverse c
    let y ← infer rows (block next.excluded (p.1,!p.2)) yes
    let n ← infer rows (block next.excluded p) no
    return .split next.used.reverse p y n

def result (p q : Cube) (ids : List Nat) (t : W40ProgramSearch.Plan) : Option Program :=
  let given := p.map statement ++ q.map turned
  let excluded := given.foldl (fun m l => block m (l.1,!l.2)) 0
  infer (ids.map (fun i => (i,smallMask i))) excluded t

def accepts (p q : Cube) (ids : List Nat) (t : W40ProgramSearch.Plan) : Bool :=
  match result p q ids t with
  | none => false
  | some prog => W40BranchProgram.check p q prog

theorem target {p q : Cube} {ids : List Nat} {t : W40ProgramSearch.Plan}
    (ok : accepts p q ids t = true) {h : Coloring} (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  cases hr : result p q ids t with
  | none => simp [accepts,hr] at ok
  | some s => exact W40BranchProgram.target (t:=s) (by simpa only [accepts,hr] using ok) hp hq

end W40NumericSearch
#print axioms W40NumericSearch.target
