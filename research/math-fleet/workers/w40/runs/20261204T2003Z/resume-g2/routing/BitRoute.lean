import Init

/-! Simultaneous unit propagation over all ports in a clause network. -/
namespace W40BitRoute

abbrev Stage := Nat × Nat
def switch (x : Nat) (stage : Stage) : Nat :=
  let q := (x ^^^ (x >>> stage.1)) &&& stage.2
  x ^^^ (q ||| (q <<< stage.1))

def forward (xs : List Stage) (x : Nat) := xs.foldl switch x
def spread (xs : List Stage) (x : Nat) :=
  xs.foldl (fun v s => v ||| ((v <<< s.1) &&& s.2)) x
def collect (xs : List Stage) (x : Nat) :=
  xs.foldr (fun s v => v ||| ((v &&& s.2) >>> s.1)) x

structure Circuit where
  ascending : List Stage
  descending : List Stage
  copies : List Stage
  negative : Nat
  padding : Nat
  starts : Nat

def swapSigns (x m : Nat) : Nat :=
  let w := (x ^^^ (x >>> 1)) &&& m
  x ^^^ w ^^^ (w <<< 1)

def step (k : Circuit) (state : Nat) : Option Nat :=
  let raw := swapSigns (forward k.descending state) k.negative ||| k.padding
  let a := raw &&& k.starts
  let b := (raw >>> 2) &&& k.starts
  let c := (raw >>> 4) &&& k.starts
  let d := (raw >>> 6) &&& k.starts
  if a &&& b &&& c &&& d != 0 then none else
  let forced := ((b &&& c &&& d) <<< 1) ||| ((a &&& c &&& d) <<< 3) |||
                ((a &&& b &&& d) <<< 5) ||| ((a &&& b &&& c) <<< 7)
  let routed := forward k.ascending (swapSigns forced k.negative)
  some (state ||| spread k.copies (collect k.copies routed))

def check (k : Circuit) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, state =>
    match step k state with
    | none => true
    | some next => check k n next

end W40BitRoute
