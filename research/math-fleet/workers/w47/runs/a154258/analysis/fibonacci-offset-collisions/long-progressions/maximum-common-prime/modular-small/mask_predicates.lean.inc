def simBit (k x : Nat) : Bool :=
  let r := (x*inverse k)%50849
  (wheel k).testBit r && (wheel k).testBit (r+50849)

def wheelWindow (k x : Nat) : Nat := wheel k >>> ((x*inverse k)%50849)

def windows (x : Nat) : Nat :=
  limitMask &&& wheelWindow 1 x &&& wheelWindow 2 x &&& wheelWindow 3 x &&&
    wheelWindow 4 x &&& wheelWindow 5 x &&& wheelWindow 6 x

def far (x d : Nat) : Bool :=
  (bucket ((x+d)%50849)).all (fun y => y≤x || x+30000000<y)

def installed (x : Nat) : Bool := (List.range 6).all (fun h => simBit (h+1) x)

def physical (x : Nat) : Bool :=
  installed x && (bucket (x%50849)).contains x &&
    windows x == (1 ||| 2^(extra (x%50849))) &&
    far x 0 && far x (extra (x%50849))

def entryB (s t : Nat) : Bool := if 2≤s && 2≤t then physical (tableFib s+(tableFib t)^2) else true
