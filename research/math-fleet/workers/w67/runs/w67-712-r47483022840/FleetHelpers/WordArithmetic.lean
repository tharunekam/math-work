namespace FleetHelpers.WordArithmetic

/-- Native-compatible Boolean arithmetic for checking ground permutation rows.
The finite-family semantics are supplied by WordArithmeticBridge. -/
def bits : List Nat → Nat
  | [] => 0
  | i :: is => 2^i ||| bits is

def pairs (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (fun b => decide (a < b))).map (fun b => [a,b])

/-- Increasing lexicographic order, with bit zero assigned to [0,1,2]. -/
def triples (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (fun b => decide (a < b))).flatMap fun b =>
      ((List.range n).filter (fun c => decide (b < c))).map (fun c => [a,b,c])

def digit (word i : Nat) : Nat := (word >>> (4*i)) % 16

def permutation (n word : Nat) : List Nat := (List.range n).map (digit word)

/-- Mask bit zero is the first entry in the lexicographic dictionary. -/
def active (dict : List (List Nat)) (mask : Nat) : List (List Nat) :=
  (dict.zipIdx.filter (fun q => mask.testBit q.2)).map Prod.fst

def extendRows (n : Nat) (old pairRows : List (List Nat)) : List (List Nat) :=
  old ++ pairRows.map (fun q => q ++ [n])

def signature (edges : List (List Nat)) : Nat := bits (edges.map bits)

def relabeledSignature (word : Nat) (edges : List (List Nat)) : Nat :=
  signature (edges.map (fun e => e.map (digit word)))

def cached (n word : Nat) (source : List (List Nat)) (target : Nat) : Bool :=
  decide ((permutation (n+1) word).Perm (List.range (n+1))) &&
    decide (relabeledSignature word source = target)

def check (n base link target word : Nat) : Bool :=
  cached n word (extendRows n (active (triples n) base) (active (pairs n) link))
    (signature (active (triples (n+1)) target))

def familyCheck (n source target word : Nat) : Bool :=
  cached n word (active (triples (n+1)) source)
    (signature (active (triples (n+1)) target))

end FleetHelpers.WordArithmetic
