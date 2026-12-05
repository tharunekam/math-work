import H2OracleData
import OrderedPool

namespace H2Oracle
open W386Sweep
structure Counters where
  f : Nat
  bad : Nat
  one : Nat
  two : Nat
  three : Nat
  four : Nat

def subtract (x y : Nat) := x ^^^ (x &&& y)

def markFalse (s : Counters) (lit : Nat) : Counters :=
  if s.f.testBit lit then s else
    let hit := H2Chart.occurrence lit
    let off := hit ||| H2Chart.occurrence (opp lit)
    ⟨s.f ||| (1 <<< lit),s.bad ||| (s.one &&& hit),
     subtract s.one off ||| (s.two &&& hit),subtract s.two off ||| (s.three &&& hit),
     subtract s.three off ||| (s.four &&& hit),subtract s.four off⟩

def seed : Nat → Nat → Counters → Counters
  | 0, _, s => s
  | n+1, x, s =>
    if x=0 then s else
      let j := x.log2
      seed n (x ^^^ (1 <<< j)) (markFalse s j)

def db (n : Nat) : Nat :=
  if n < 6910 then encode (W386Source.sourceLiterals (W386Source.descriptor n))
  else H2Chart.row (n-6910)

def propose : Nat → Counters → List Nat → List Nat → List Nat
  | 0, _, _, _ => []
  | n+1, s, q, trail =>
    if s.bad ≠ 0 then (s.bad.log2::trail).reverse else
    if s.one ≠ 0 then
      let id := s.one.log2
      let rem := free (db id) s.f
      if rem=0 then (id::trail).reverse else
        let l := rem.log2
        if rem ≠ 1 <<< l || s.f.testBit (opp l) then []
        else propose n (markFalse s (opp l)) q (id::trail)
    else
      match q with
      | [] => []
      | j::js =>
        let id := 6910+j
        let rem := free (db id) s.f
        if rem=0 then (id::trail).reverse else
          let l := rem.log2
          if rem ≠ 1 <<< l || s.f.testBit (opp l) then propose n s js trail
          else propose n (markFalse s (opp l)) js (id::trail)

def reasons (i : Nat) : List Nat :=
  let start : Counters := ⟨0,0,H2Chart.init1,H2Chart.init2,H2Chart.init3,H2Chart.init4⟩
  let s := seed 128 (H2Chart.row i) start
  propose 1600 s (H2Chart.priors i) []

def good (i : Nat) : Bool := W386Ordered.run db (6910+i) 1 (reasons i) (db (6910+i))

end H2Oracle

