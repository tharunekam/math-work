import Compact33

/-! Kernel-executable two-watch propagation. The watch cache proposes reason
IDs, but every accepted step is checked again by Rup.go against the original
immutable database. Soundness is independent of the search heuristic. -/
namespace Packing33Pilot.Rup.Watched
open Std.Sat

abbrev Code := Nat

def negateCode (l : Code) : Code := if l%2=0 then l+1 else l-1
def literalCode (l : Lit) : Code := 2*l.1+(if l.2 then 1 else 0)

structure W where
  rows : Array (List Code)
  buckets : Array (List Nat)
  values : Array Nat
  why : Array Nat
  trail : List Code
  todo : List Code
  contradiction : Option Nat

def initial (n : Nat) : W :=
  ⟨#[],Array.replicate (2*n+2) [],Array.replicate (n+1) 0,Array.replicate (n+1) 0,[],[],none⟩

def status (w : W) (l : Code) : Nat :=
  let b := (w.values[l/2]?).getD 0
  if b=0 then 0 else if b=l%2+1 then 2 else 1

def assign (w : W) (l : Code) (reason : Nat) : W :=
  { w with values := w.values.setIfInBounds (l/2) (l%2+1), why := w.why.setIfInBounds (l/2) reason,
           trail := l::w.trail, todo := l::w.todo }

def keep (w : W) (l i : Nat) : W :=
  { w with buckets := w.buckets.setIfInBounds l (i::(w.buckets[l]?).getD []) }

def putBack (w : W) (l : Nat) (rest : List Nat) : W :=
  { w with buckets := w.buckets.setIfInBounds l (rest++(w.buckets[l]?).getD []) }

def visitBucket (stale : Code) : List Nat → W → W × Option Nat
  | [], w => (w,none)
  | i::rest, w =>
    match (w.rows[i]?).getD [] with
    | a::b::tail =>
      if a≠stale ∧ b≠stale then visitBucket stale rest w
      else
        let other := if a=stale then b else a
        if status w other=2 then visitBucket stale rest (keep w stale i)
        else
          match tail.find? (fun l => status w l != 1) with
          | some r =>
            let row := other::r::stale::(tail.erase r)
            let w' := keep {w with rows := w.rows.setIfInBounds i row} r i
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
      let bucket := (w.buckets[stale]?).getD []
      let w' := {w with todo := rest, buckets := w.buckets.setIfInBounds stale []}
      let (s,err) := visitBucket stale bucket w'
      match err with
      | some i => (s,some i)
      | none => propagate k s

def install (fuel : Nat) (w : W) (c : Clause) : W :=
  let ls := c.map literalCode
  let avail := ls.filter (fun l => status w l != 1)
  let row := avail ++ ls.filter (fun l => status w l == 1)
  let i := w.rows.size
  let s := {w with rows := w.rows.push row}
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

def markVars (ls : List Code) (excludedVar : Option Nat) (bits : Nat) : Nat :=
  ls.foldl (fun b l => if some (l/2)=excludedVar then b else b ||| 2^(l/2)) bits

def reasons (w : W) (fail : Nat) (excludedVar : Option Nat) : List Nat := Id.run do
  let mut used := markVars ((w.rows[fail]?).getD []) excludedVar 0
  let mut out := [fail]
  for yes in w.trail do
    let v := yes/2
    if used.testBit v then
      let rid := (w.why[v]?).getD 0
      if rid>0 then
        let i := rid-1
        out := i::out
        used := markVars ((w.rows[i]?).getD []) (some v) used
  return out

/-- Return the reason for a failed assumption, if an assignment already
contradicts the negation of the target. A tautology may return no proposal. -/
def assumeNeg : List Lit → W → W × Option (Nat × Nat)
  | [], w => (w,none)
  | l::ls, w =>
    let c := literalCode l
    if status w c=2 then
      let i := (w.why[c/2]?).getD 0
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
  (List.range m).foldl (fun s i => install (numVars+2) s (db i)) (initial numVars)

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

end Packing33Pilot.Rup.Watched

namespace Packing33Pilot.Rup.Watched

private def fromRows (arr : Array Clause) (i : Nat) : Clause := (arr[i]?).getD []

private def db213590 := fromRows #[
  [(3599,false),(3723,false)],
  [(3599,false),(3724,false)],
  [(3721,true),(3723,true),(3724,true),(4901,true)],
  [(3599,false),(3721,true),(4901,true)]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem watched213590 : verifiedStep db213590 3 4901 = true := by
  decide +kernel

private def deniedControl := fromRows #[[(3599,false),(3723,false)],[(3599,false),(3724,false)],[(3721,true),(3723,true),(3724,true),(4901,true)],[(3599,true)],[(3721,false)],[(4901,false)],[]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem watchedTerminalControl : verifyFrom deniedControl 4901 1 6 (prefixState deniedControl 6 4901) = true := by
  decide +kernel

private def db209395 := fromRows #[
  [(515,true),(508,true),(513,true),(268,true),(382,true),(384,true),(389,true),(391,true),(260,true),(259,true),(505,true),(506,true),(510,true),(267,true),(514,true),(509,true)],
  [(515,false),(993,true)],
  [(508,false)],
  [(391,false)],
  [(384,false)],
  [(382,false)],
  [(267,false)],
  [(260,false)],
  [(389,false)],
  [(268,false)],
  [(259,false)],
  [(506,false)],
  [(505,false)],
  [(513,false),(993,true)],
  [(510,false)],
  [(509,false)],
  [(993,true),(514,true)]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem watched209395 : verifiedStep db209395 16 993 = true := by
  decide +kernel

private def db213735 := fromRows #[
  [(7773,false),(7778,true)],
  [(4837,false),(7773,false),(7779,true)],
  [(7778,false),(7783,true)],
  [(7779,false),(7784,true)],
  [(7783,false),(7788,true)],
  [(7784,false),(7789,true)],
  [(7788,false),(7793,true)],
  [(7789,false),(7794,true)],
  [(7793,false),(7798,true)],
  [(7794,false),(7799,true)],
  [(7798,false),(7803,true)],
  [(7799,false),(7804,true)],
  [(7803,false),(7808,true)],
  [(7804,false),(7809,true)],
  [(7808,false),(7813,true)],
  [(7809,false),(7814,true)],
  [(7813,false),(7818,true)],
  [(7814,false),(7819,true)],
  [(7818,false),(7823,true)],
  [(7819,false),(7824,true)],
  [(7823,false),(7828,true)],
  [(7824,false),(7829,true)],
  [(7828,false),(7833,true)],
  [(7829,false),(7834,true)],
  [(7833,false),(7838,true)],
  [(7834,false),(7839,true)],
  [(7838,false),(7843,true)],
  [(7839,false),(7844,true)],
  [(7843,false),(7848,true)],
  [(7844,false),(7849,true)],
  [(4869,false),(7848,false),(7854,true)],
  [(4869,false),(7849,false),(7855,true)],
  [(7854,false),(7859,true)],
  [(7855,false),(7860,true)],
  [(7859,false),(7864,true)],
  [(7860,false),(7865,true)],
  [(7864,false),(7869,true)],
  [(7865,false),(7870,true)],
  [(7869,false),(7874,true)],
  [(7870,false),(7875,true)],
  [(7874,false),(7879,true)],
  [(7875,false),(7880,true)],
  [(7879,false),(7884,true)],
  [(7880,false),(7885,true)],
  [(7884,false),(7889,true)],
  [(7885,false),(7890,true)],
  [(7889,false),(7894,true)],
  [(7890,false),(7895,true)],
  [(7894,false),(7899,true)],
  [(7895,false),(7900,true)],
  [(7899,false),(7904,true)],
  [(7900,false),(7905,true)],
  [(7904,false),(7909,true)],
  [(7905,false),(7910,true)],
  [(7909,false),(7914,true)],
  [(7910,false),(7915,true)],
  [(7914,false),(7919,true)],
  [(7915,false),(7920,true)],
  [(7919,false),(7924,true)],
  [(7920,false),(7925,true)],
  [(4901,false),(7924,false),(7930,true)],
  [(4901,false),(7925,false)],
  [(4902,false),(7930,false)],
  [(4869,false),(4901,false),(4837,true),(4902,true),(4868,true)],
  [(7773,false),(4901,false),(4868,true),(4869,false)]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem watched213735 : verifiedStep db213735 64 7930 = true := by
  decide +kernel

private def db234602 := fromRows #[
  [(2481,false),(2487,false)],
  [(2359,false),(2487,false)],
  [(2363,false),(2487,false)],
  [(2487,false),(2605,false)],
  [(2481,true),(2483,true),(2484,true),(2605,true),(2607,true),(2729,true),(2730,true),(2731,true),(4571,true)],
  [(2482,false),(2487,false)],
  [(2483,false),(2487,false)],
  [(2484,false),(2487,false)],
  [(2487,false),(2608,false)],
  [(2487,false),(2729,false)],
  [(2487,false),(2730,false)],
  [(2605,true),(2607,true),(2608,true),(2729,true),(2731,true),(2853,true),(2854,true),(2855,true),(4604,true)],
  [(2607,false),(2857,false)],
  [(2853,false),(2857,false)],
  [(2854,false),(2857,false)],
  [(2731,false),(2857,false)],
  [(2855,false),(2857,false)],
  [(6813,false),(6818,true)],
  [(6818,false),(6823,true)],
  [(6823,false),(6828,true)],
  [(6828,false),(6833,true)],
  [(6833,false),(6838,true)],
  [(6838,false),(6843,true)],
  [(6843,false),(6848,true)],
  [(6848,false),(6853,true)],
  [(6853,false),(6858,true)],
  [(6858,false),(6863,true)],
  [(6863,false),(6868,true)],
  [(6868,false),(6873,true)],
  [(6873,false),(6878,true)],
  [(6878,false),(6883,true)],
  [(6883,false),(6888,true)],
  [(6888,false),(6893,true)],
  [(6893,false),(6898,true)],
  [(6898,false),(6903,true)],
  [(6903,false),(6908,true)],
  [(6908,false),(6913,true)],
  [(6913,false),(6918,true)],
  [(6918,false),(6923,true)],
  [(6923,false),(6928,true)],
  [(6928,false),(6933,true)],
  [(6933,false),(6938,true)],
  [(6938,false),(6943,true)],
  [(6943,false),(6948,true)],
  [(6948,false),(6953,true)],
  [(6953,false),(6958,true)],
  [(6958,false),(6963,true)],
  [(6963,false),(6968,true)],
  [(6968,false),(6973,true)],
  [(6973,false),(6978,true)],
  [(6977,false),(6982,true)],
  [(6978,false),(6983,true)],
  [(6982,false),(6987,true)],
  [(6983,false),(6988,true)],
  [(6987,false),(6992,true)],
  [(6988,false),(6993,true)],
  [(6992,false),(6997,true)],
  [(6993,false),(6998,true)],
  [(6997,false),(7002,true)],
  [(6998,false),(7003,true)],
  [(7002,false),(7007,true)],
  [(7003,false),(7008,true)],
  [(7007,false),(7012,true)],
  [(7008,false),(7013,true)],
  [(7012,false),(7017,true)],
  [(7013,false),(7018,true)],
  [(7017,false),(7022,true)],
  [(7018,false),(7023,true)],
  [(7022,false),(7027,true)],
  [(7023,false),(7028,true)],
  [(7027,false),(7032,true)],
  [(7028,false),(7033,true)],
  [(7032,false),(7037,true)],
  [(7033,false),(7038,true)],
  [(7037,false),(7042,true)],
  [(7038,false),(7043,true)],
  [(7042,false),(7047,true)],
  [(7043,false),(7048,true)],
  [(7047,false),(7052,true)],
  [(7048,false),(7053,true)],
  [(7052,false),(7057,true)],
  [(7053,false),(7058,true)],
  [(7057,false),(7062,true)],
  [(7058,false),(7063,true)],
  [(7062,false),(7067,true)],
  [(7063,false),(7068,true)],
  [(7067,false),(7072,true)],
  [(7068,false),(7073,true)],
  [(7072,false),(7077,true)],
  [(7073,false),(7078,true)],
  [(7077,false),(7082,true)],
  [(7078,false),(7083,true)],
  [(7082,false),(7087,true)],
  [(7083,false),(7088,true)],
  [(7087,false),(7092,true)],
  [(7088,false),(7093,true)],
  [(7092,false),(7097,true)],
  [(7093,false),(7098,true)],
  [(7097,false),(7102,true)],
  [(7098,false),(7103,true)],
  [(7102,false),(7107,true)],
  [(7103,false),(7108,true)],
  [(7107,false),(7112,true)],
  [(7108,false),(7113,true)],
  [(7112,false),(7117,true)],
  [(7113,false),(7118,true)],
  [(7117,false),(7122,true)],
  [(7118,false),(7123,true)],
  [(4571,false),(7122,false),(7128,true)],
  [(7128,false),(7133,true)],
  [(7133,false),(7138,true)],
  [(7138,false),(7143,true)],
  [(7143,false),(7148,true)],
  [(7148,false),(7153,true)],
  [(7153,false),(7158,true)],
  [(7158,false),(7163,true)],
  [(7163,false),(7168,true)],
  [(7168,false),(7173,true)],
  [(7173,false),(7178,true)],
  [(7178,false),(7183,true)],
  [(7183,false),(7188,true)],
  [(7188,false),(7193,true)],
  [(7193,false),(7198,true)],
  [(7198,false),(7203,true)],
  [(4604,false),(7203,false)],
  [(4571,false),(7123,false)],
  [(2481,true),(2359,true),(2363,true),(2483,true),(2482,true),(6977,true),(6813,true)],
  [(2857,true),(2487,false),(3106,true)],
  [(2487,false),(3106,true)]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem watched234602 : verifiedStep db234602 128 7203 = true := by
  decide +kernel

end Packing33Pilot.Rup.Watched
