import Compact33

/-! Sparse kernel-executable two-watch propagation. The watch cache proposes reason
IDs, but every accepted step is checked again by Rup.go against the original
immutable database. Soundness is independent of the search heuristic. -/
namespace Packing33Pilot.Rup.SparseWatched
open Std.Sat

abbrev Code := Nat

def negateCode (l : Code) : Code := if l%2=0 then l+1 else l-1
def literalCode (l : Lit) : Code := 2*l.1+(if l.2 then 1 else 0)

/-- A persistent, sparse binary map. Only the path to a changed key is copied.
The depth bound accommodates every p00 clause index and signed literal code. -/
inductive Index (α : Type) where
  | empty
  | node (atKey : Option α) (even odd : Index α)

namespace Index

def parts {α : Type} : Index α → Option α × Index α × Index α
  | .empty => (none,.empty,.empty)
  | .node v l r => (v,l,r)

def seek {α : Type} (fallback : α) : Nat → Nat → Index α → α
  | 0, _, _ => fallback
  | _+1, _, .empty => fallback
  | _+1, 0, .node v _ _ => v.getD fallback
  | level+1, n+1, .node _ l r =>
    if n%2=0 then seek fallback level (n/2) l else seek fallback level (n/2) r

def put {α : Type} (v : α) : Nat → Nat → Index α → Index α
  | 0, _, tree => tree
  | level+1, key, tree =>
    let (old,l,r) := parts tree
    match key with
    | 0 => .node (some v) l r
    | n+1 =>
      if n%2=0 then .node old (put v level (n/2) l) r
      else .node old l (put v level (n/2) r)

def read {α : Type} (tree : Index α) (key : Nat) (fallback : α) : α :=
  seek fallback 25 key tree

def write {α : Type} (tree : Index α) (key : Nat) (v : α) : Index α :=
  put v 25 key tree

end Index

structure W where
  rows : Index (List Code)
  count : Nat
  buckets : Index (List Nat)
  values : Index Nat
  why : Index Nat
  trail : List Code
  todo : List Code
  contradiction : Option Nat

def initial : W := ⟨.empty,0,.empty,.empty,.empty,[],[],none⟩

def status (w : W) (l : Code) : Nat :=
  let b := w.values.read (l/2) 0
  if b=0 then 0 else if b=l%2+1 then 2 else 1

def assign (w : W) (l : Code) (reason : Nat) : W :=
  { w with values := w.values.write (l/2) (l%2+1), why := w.why.write (l/2) reason,
           trail := l::w.trail, todo := l::w.todo }

def keep (w : W) (l i : Nat) : W :=
  { w with buckets := w.buckets.write l (i::w.buckets.read l []) }

def putBack (w : W) (l : Nat) (rest : List Nat) : W :=
  { w with buckets := w.buckets.write l (rest++w.buckets.read l []) }

def visitBucket (stale : Code) : List Nat → W → W × Option Nat
  | [], w => (w,none)
  | i::rest, w =>
    match w.rows.read i [] with
    | a::b::tail =>
      if a≠stale ∧ b≠stale then visitBucket stale rest w
      else
        let other := if a=stale then b else a
        if status w other=2 then visitBucket stale rest (keep w stale i)
        else
          match tail.find? (fun l => status w l != 1) with
          | some r =>
            let row := other::r::stale::(tail.erase r)
            let w' := keep {w with rows := w.rows.write i row} r i
            visitBucket stale rest w'
          | none =>
            let w' := keep w stale i
            if status w other=1 then (putBack w' stale rest,some i)
            else visitBucket stale rest (assign w' other (i+1))
    | _ => visitBucket stale rest w

def propagate : Nat → W → W × Option Nat
  | 0, w => (w,none)
  | k+1, w =>
    match w.todo with
    | [] => (w,none)
    | yes::rest =>
      let stale := negateCode yes
      let bucket := w.buckets.read stale []
      let w' := {w with todo := rest, buckets := w.buckets.write stale []}
      let (s,err) := visitBucket stale bucket w'
      match err with
      | some i => (s,some i)
      | none => propagate k s

def install (fuel : Nat) (w : W) (c : Clause) : W :=
  let ls := c.map literalCode
  let avail := ls.filter (fun l => status w l != 1)
  let row := avail ++ ls.filter (fun l => status w l == 1)
  let i := w.count
  let s := {w with rows := w.rows.write i row, count := i+1}
  let s := match row with
    | a::b::_ => keep (keep s a i) b i
    | _ => s
  if w.contradiction.isSome then s
  else
    match avail with
    | [] => {s with contradiction := some i}
    | _ =>
      let s := match avail with
        | [a] => if status s a=0 then assign s a (i+1) else s
        | _ => s
      let (s,fail) := propagate fuel s
      {s with contradiction := fail}

def markVars (ls : List Code) (excludedVar : Option Nat) (bits : Index Bool) : Index Bool :=
  ls.foldl (fun b l => if some (l/2)=excludedVar then b else b.write (l/2) true) bits

def reasons (w : W) (fail : Nat) (excludedVar : Option Nat) : List Nat := Id.run do
  let mut used := markVars (w.rows.read fail []) excludedVar .empty
  let mut out := [fail]
  for yes in w.trail do
    let v := yes/2
    if used.read v false then
      let rid := w.why.read v 0
      if rid>0 then
        let i := rid-1
        out := i::out
        used := markVars (w.rows.read i []) (some v) used
  return out

/-- Return the reason for a failed assumption, if an assignment already
contradicts the negation of the target. A tautology may return no proposal. -/
def assumeNeg : List Lit → W → W × Option (Nat × Nat)
  | [], w => (w,none)
  | l::ls, w =>
    let c := literalCode l
    if status w c=2 then
      let i := w.why.read (c/2) 0
      (w, if i=0 then none else some (i-1,c/2))
    else if status w c=0 then assumeNeg ls (assign w (negateCode c) 0)
    else assumeNeg ls w

def rollback (base changed : W) : W :=
  {changed with values := base.values, why := base.why, trail := base.trail,
                todo := base.todo, contradiction := base.contradiction}

def trial (fuel : Nat) (base : W) (c : Clause) : W × List Nat :=
  match base.contradiction with
  | some fail => (base,reasons base fail none)
  | none =>
    let (s,bad) := assumeNeg c base
    match bad with
    | some (i,v) => (base,reasons s i (some v))
    | none =>
      let (s,fail) := propagate fuel s
      (rollback base s, match fail with | none => [] | some i => reasons s i none)

def prefixState (db : Nat → Clause) (m numVars : Nat) : W :=
  (List.range m).foldl (fun s i => install (numVars+2) s (db i)) initial

def verifyFrom (db : Nat → Clause) (numVars : Nat) : Nat → Nat → W → Bool
  | 0, _, _ => false
  | left+1, i, w =>
    let c := db i
    let (s,hints) := trial (numVars+2) w c
    go db i hints (start c) &&
      (if c=[] then true else verifyFrom db numVars left (i+1) (install (numVars+2) s c))

theorem replayed {db : Nat → Clause} {i : Nat} {hints : List Nat}
    (ok : go db i hints (start (db i))=true) (v : Nat → Bool)
    (inputs : ∀ j < i, (db j).eval v=true) : (db i).eval v=true := by
  by_contra fail
  apply go_sound _ _ v inputs _ _ _ ok
  apply denied_start
  intro l hl eq
  exact fail (List.any_eq_true.mpr ⟨l,hl,by simpa using eq⟩)

theorem verifyFrom_sound (db : Nat → Clause) (numVars left i : Nat) (w : W)
    (ok : verifyFrom db numVars left i w=true) (v : Nat → Bool)
    (inputs : ∀ j < i, (db j).eval v=true) : False := by
  induction left generalizing i w with
  | zero => simp [verifyFrom] at ok
  | succ k ih =>
    rcases he : trial (numVars+2) w (db i) with ⟨s,hints⟩
    simp only [verifyFrom,he] at ok
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp ok
    have sat := replayed step v inputs
    split at rest
    next empty => simp [empty,CNF.Clause.eval] at sat
    next nonempty =>
      apply ih _ _ rest
      intro j hj
      by_cases same : j=i
      · simpa [same] using sat
      · exact inputs j (by omega)

def verifiedStep (db : Nat → Clause) (i numVars : Nat) : Bool :=
  let (_, hints) := trial (numVars+2) (prefixState db i numVars) (db i)
  go db i hints (start (db i))

end Packing33Pilot.Rup.SparseWatched
