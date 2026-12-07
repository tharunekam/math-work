import Init.Omega

namespace TangentMatchingSplit

def c0_1 (j : Nat) : Int := (if j ≤ 1 then (471 : Int) else if 8 ≤ j then -471 else 0) + (if j ≤ 2 then (312 : Int) else if 7 ≤ j then -312 else 0) + (if j ≤ 4 then (1461 : Int) else if 5 ≤ j then -1461 else 0)
def c0_2 (j : Nat) : Int := (if j ≤ 1 then (855 : Int) else if 7 ≤ j then -855 else 0) + (if j ≤ 2 then (621 : Int) else if 6 ≤ j then -621 else 0) + (if j ≤ 3 then (768 : Int) else if 5 ≤ j then -768 else 0)
def c0_3 (j : Nat) : Int := (if j ≤ 0 then (546 : Int) else if 7 ≤ j then -546 else 0) + (if j ≤ 1 then (753 : Int) else if 6 ≤ j then -753 else 0) + (if j ≤ 2 then (576 : Int) else if 5 ≤ j then -576 else 0) + (if j ≤ 3 then (369 : Int) else if 4 ≤ j then -369 else 0)
def c0_4 (j : Nat) : Int := (if j ≤ 0 then (648 : Int) else if 6 ≤ j then -648 else 0) + (if j ≤ 1 then (738 : Int) else if 5 ≤ j then -738 else 0) + (if j ≤ 2 then (561 : Int) else if 4 ≤ j then -561 else 0)
def c0_5 (j : Nat) : Int := (if j ≤ 0 then (723 : Int) else if 5 ≤ j then -723 else 0) + (if j ≤ 1 then (561 : Int) else if 4 ≤ j then -561 else 0) + (if j ≤ 2 then (369 : Int) else if 3 ≤ j then -369 else 0)
def c0_6 (j : Nat) : Int := (if j ≤ 0 then (627 : Int) else if 4 ≤ j then -627 else 0) + (if j ≤ 1 then (768 : Int) else if 3 ≤ j then -768 else 0)
def c0_7 (j : Nat) : Int := (if j ≤ 0 then (738 : Int) else if 3 ≤ j then -738 else 0) + (if j ≤ 1 then (399 : Int) else if 2 ≤ j then -399 else 0)
def c0_8 (j : Nat) : Int := (if j ≤ 0 then (843 : Int) else if 2 ≤ j then -843 else 0)
def c0_9 (j : Nat) : Int := (if j ≤ 0 then (546 : Int) else if 1 ≤ j then -546 else 0)
def c1_1 (j : Nat) : Int := (if j ≤ 0 then (1092 : Int) else if 10 ≤ j then -546 else 0)
def c1_2 (j : Nat) : Int := (if j ≤ 0 then (1092 : Int) else if 9 ≤ j then -546 else 0)
def c1_3 (j : Nat) : Int := (if j ≤ 0 then (1092 : Int) else if 8 ≤ j then -546 else 0)
def c1_4 (j : Nat) : Int := (if j ≤ 0 then (1092 : Int) else if 7 ≤ j then -546 else 0)
def c1_5 (j : Nat) : Int := (if j ≤ 0 then (1092 : Int) else if 6 ≤ j then -546 else 0)
def c1_6 (j : Nat) : Int := (if j ≤ 0 then (1092 : Int) else if 5 ≤ j then -546 else 0)
def c1_7 (j : Nat) : Int := (if j ≤ 0 then (1092 : Int) else if 4 ≤ j then -546 else 0)
def c1_8 (j : Nat) : Int := (if j ≤ 1 then (1092 : Int) else if 2 ≤ j then -546 else 0)
def c1_9 (j : Nat) : Int := (if j ≤ 0 then (1092 : Int) else if 2 ≤ j then -546 else 0)

def value (tripled : Bool) (w j : Nat) : Int :=
  match tripled,w with
  | false, 1 => c0_1 j
  | false, 2 => c0_2 j
  | false, 3 => c0_3 j
  | false, 4 => c0_4 j
  | false, 5 => c0_5 j
  | false, 6 => c0_6 j
  | false, 7 => c0_7 j
  | false, 8 => c0_8 j
  | false, 9 => c0_9 j
  | true, 1 => c1_1 j
  | true, 2 => c1_2 j
  | true, 3 => c1_3 j
  | true, 4 => c1_4 j
  | true, 5 => c1_5 j
  | true, 6 => c1_6 j
  | true, 7 => c1_7 j
  | true, 8 => c1_8 j
  | true, 9 => c1_9 j
  | _, _ => 0

def test (tripled : Bool) (k j : Nat) (ws : List Nat) : Bool :=
  let total := 19+k-j
  let privateCount := 4-ws.length
  if ws.sum+privateCount ≤ total && total ≤ ws.sum+9*privateCount then
    let correction : Int := (if k==4 then 564 else 0) - (if k==1 then 141 else 0)
    let right : Int := 46032 + correction - 60*(j:Int) + (ws.map (fun a => value tripled a j)).sum
    decide (2244*(total:Int) ≤ right)
  else true

/-- Explicitly traverse weakly increasing tangent weights 1..9, without generating a materialized
list of all multisets in kernel memory. -/
def extensions (tripled : Bool) (k j : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, ws => test tripled k j ws
  | d+1, lower, ws => (List.range (10-lower)).all fun delta =>
      let a := lower+delta
      extensions tripled k j d a (a::ws)

def atDegree (j : Nat) (t : Bool) (k : Nat) : Bool :=
  extensions t k j (if t then 1 else k) 1 []

end TangentMatchingSplit
