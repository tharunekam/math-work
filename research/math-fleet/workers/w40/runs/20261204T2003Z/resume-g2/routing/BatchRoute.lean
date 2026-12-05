import BitRoute

/-! Propagate all terminal assignments in a single natural number. -/
namespace W40BitRoute

def repeatStages (factor : Nat) (stages : List Stage) : List Stage :=
  stages.map fun p => (p.1, p.2 * factor)

def repeatCircuit (factor : Nat) (k : Circuit) : Circuit :=
  ⟨repeatStages factor k.ascending, repeatStages factor k.descending, repeatStages factor k.copies,
   k.negative * factor, k.padding * factor, k.starts * factor⟩

def ports (k : Circuit) (s : Nat) : Nat :=
  swapSigns (forward k.descending s) k.negative ||| k.padding

def forcePorts (k : Circuit) (p : Nat) : Nat :=
  let a := p &&& k.starts
  let b := (p >>> 2) &&& k.starts
  let c := (p >>> 4) &&& k.starts
  let d := (p >>> 6) &&& k.starts
  ((b &&& c &&& d) <<< 1) ||| ((a &&& c &&& d) <<< 3) |||
    ((a &&& b &&& d) <<< 5) ||| ((a &&& b &&& c) <<< 7)

def next (k : Circuit) (s : Nat) : Nat :=
  let intoGroups := forward k.ascending (swapSigns (forcePorts k (ports k s)) k.negative)
  s ||| spread k.copies (collect k.copies intoGroups)

def conflicts (k : Circuit) (s : Nat) : Nat :=
  let raw := ports k s
  raw &&& (raw >>> 2) &&& (raw >>> 4) &&& (raw >>> 6) &&& k.starts

def eachBlock (width : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x => (x % 2^width != 0) && eachBlock width n (x >>> width)

def run (k : Circuit) (width size : Nat) : Nat → Nat → Bool
  | 0, s => eachBlock width size (conflicts k s)
  | n+1, s => run k width size n (next k s)

theorem move {k : Circuit} {w c n s b : Nat}
    (eq : next k s = b) (after : run k w c n b = true) : run k w c (n+1) s = true := by
  simpa only [run, eq] using after

end W40BitRoute
