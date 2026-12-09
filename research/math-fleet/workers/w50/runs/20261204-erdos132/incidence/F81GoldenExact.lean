import Init

/-! Kernel-reduction candidates for the exact golden-field Gram certificates.
These finite integer checks do not prove the general valuation transfer. -/
namespace Erdos132.F81GoldenExact

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def digit (n k : Nat) : Int := Int.ofNat (n / 3^k % 3)
def encode (u : Nat → Int) : Nat :=
  (u 0 % 3).toNat + 3 * (u 1 % 3).toNat +
  9 * (u 2 % 3).toNat + 27 * (u 3 % 3).toNat

def fadd (a b : Nat) : Nat := encode (fun k => digit a k + digit b k)
def fsub (a b : Nat) : Nat := encode (fun k => digit a k - digit b k)

def conv (u v : Nat → Int) (k : Nat) : Int :=
  (List.range 4).foldl
    (fun s i => if i ≤ k ∧ k-i < 4 then s + u i * v (k-i) else s) 0

def reduced (u v : Nat → Int) (k : Nat) : Int :=
  match k with
  | 0 => conv u v 0 + conv u v 4
  | 1 => conv u v 1 - conv u v 4 + conv u v 5
  | 2 => conv u v 2 - conv u v 5 + conv u v 6
  | 3 => conv u v 3 - conv u v 6
  | _ => 0

def fmul (a b : Nat) : Nat := encode (reduced (digit a) (digit b))
def frob (a : Nat) : Nat := (List.range 9).foldl (fun s _ => fmul s a) 1

abbrev Q := Int × Int

def plus (a b : Q) : Q := (a.1+b.1,a.2+b.2)
def minus (a b : Q) : Q := (a.1-b.1,a.2-b.2)
def times (a b : Q) : Q :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1+3*a.2*b.2)

def red (a : Q) : Nat :=
  fadd (a.1 % 3).toNat (fmul (a.2 % 3).toNat 75)

def posOn (a : Q) (lo hi : Int) : Bool :=
  decide (0 < 100*a.1 + a.2*(if 0 ≤ a.2 then lo else hi))

def positive (a : Q) : Bool := posOn a 38 39 && posOn a 261 262

def pts (b : Bool) : List Nat :=
  if b then [0,1,3,11,14,35,39,43,56,65,71]
  else [0,1,3,5,10,23,27,29,34,43,57]

def palette : List Nat := [1,2,43,44,75,76,77]

def v (b : Bool) (r : Nat) : Q :=
  match r with
  | 1 => (1,0)
  | 2 => if b then (8,-3) else (-1,3)
  | 43 => if b then (4,-1) else (1,2)
  | 44 => if b then (11,-4) else (-1,5)
  | 75 => if b then (15,-5) else (0,1)
  | 76 => (1,1)
  | 77 => if b then (29,-11) else (-1,4)
  | _ => (0,0)

def norm (b : Bool) (i j : Nat) : Nat :=
  let a := fsub (pts b)[i]! (pts b)[j]!
  fmul a (frob a)

def d (b : Bool) (i j : Nat) : Q := v b (norm b i j)

def gram (b : Bool) (i j : Nat) : Q :=
  minus (plus (d b 0 i) (d b 0 j)) (d b i j)

def det (b : Bool) : Q :=
  minus (times (gram b 1 1) (gram b 2 2))
    (times (gram b 1 2) (gram b 2 1))

def rhs (b : Bool) (i j : Nat) : Q :=
  plus
    (minus (times (times (gram b i 1) (gram b j 1)) (gram b 2 2))
      (times (plus (times (gram b i 1) (gram b j 2))
        (times (gram b i 2) (gram b j 1))) (gram b 1 2)))
    (times (times (gram b i 2) (gram b j 2)) (gram b 1 1))

def edges : List (Nat × Nat) :=
  (List.range 11).flatMap (fun i =>
    ((List.range 11).filter (fun j => decide (i < j))).map (fun j => (i,j)))

def allPairs : List (Nat × Nat) :=
  (List.range 11).flatMap (fun i => (List.range 11).map (fun j => (i,j)))

def gramCheck (b : Bool) : Bool :=
  allPairs.all (fun e => times (det b) (gram b e.1 e.2) == rhs b e.1 e.2)

def profile (b : Bool) : List Nat :=
  palette.map (fun r => (edges.filter (fun e => norm b e.1 e.2 == r)).length)

theorem parameter_residue : fmul 75 75 = 2 ∧ frob 75 = 75 := by decide

theorem exact_distances :
    ([false,true] : List Bool).all (fun b =>
      palette.all (fun r => red (v b r) == r && positive (v b r))) = true := by
  decide

theorem exact_edge_labels :
    ([false,true] : List Bool).all (fun b =>
      edges.all (fun e => palette.contains (norm b e.1 e.2))) = true := by
  decide

theorem exact_determinants :
    det false = (-4,11) ∧ det true = (11,-4) ∧
    positive (det false) = true ∧ positive (det true) = true ∧
    red (det false) ≠ 0 ∧ red (det true) ≠ 0 := by
  decide

theorem exact_gram_A : gramCheck false = true := by decide
theorem exact_gram_B : gramCheck true = true := by decide

theorem exact_profiles :
    profile false = [11,11,4,4,17,4,4] ∧
    profile true = [5,5,15,15,5,5,5] := by decide

#print axioms parameter_residue
#print axioms exact_distances
#print axioms exact_edge_labels
#print axioms exact_determinants
#print axioms exact_gram_A
#print axioms exact_gram_B
#print axioms exact_profiles

end Erdos132.F81GoldenExact
