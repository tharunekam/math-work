import Std

/-! Exact finite data for six-colour alcoved simplices. Prefix coordinates
put the lattice on the first five partial sums. Adjacent ray differences
are signed unit vectors; every rank word therefore gives a lattice simplex
of determinant ±1. -/
namespace FleetHelpers.SixAlcoved

structure RankWord where
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  r5 : Nat
deriving DecidableEq, Repr

def admissible (p : RankWord) : Bool :=
  let xs := [p.r1,p.r2,p.r3,p.r4,p.r5]
  ([1,2,3,4,5] : List Nat).all (fun i => xs.contains i) &&
    (((if p.r1 > p.r2 then 1 else 0) + (if p.r2 > p.r3 then 1 else 0) +
      (if p.r3 > p.r4 then 1 else 0) + (if p.r4 > p.r5 then 1 else 0) : Nat) == 2)

/-- Column h is the indicator of h in each cyclic half-open rank interval. -/
def inside (l r h : Nat) : Bool :=
  if l<r then decide (l≤h ∧ h<r) else decide (l≤h ∨ h<r)

def ranks (p : RankWord) : List Nat := [p.r1,p.r2,p.r3,p.r4,p.r5]
def catalog : List RankWord :=
  [⟨1,2,5,4,3⟩,
   ⟨1,3,2,5,4⟩,
   ⟨1,3,5,4,2⟩,
   ⟨1,4,2,5,3⟩,
   ⟨1,4,3,2,5⟩,
   ⟨1,4,3,5,2⟩,
   ⟨1,4,5,3,2⟩,
   ⟨1,5,2,4,3⟩,
   ⟨1,5,3,2,4⟩,
   ⟨1,5,3,4,2⟩,
   ⟨1,5,4,2,3⟩,
   ⟨2,1,3,5,4⟩,
   ⟨2,1,4,3,5⟩,
   ⟨2,1,4,5,3⟩,
   ⟨2,1,5,3,4⟩,
   ⟨2,3,1,5,4⟩,
   ⟨2,3,5,4,1⟩,
   ⟨2,4,1,5,3⟩,
   ⟨2,4,3,1,5⟩,
   ⟨2,4,3,5,1⟩,
   ⟨2,4,5,3,1⟩,
   ⟨2,5,1,4,3⟩,
   ⟨2,5,3,1,4⟩,
   ⟨2,5,3,4,1⟩,
   ⟨2,5,4,1,3⟩,
   ⟨3,1,2,5,4⟩,
   ⟨3,1,4,2,5⟩,
   ⟨3,1,4,5,2⟩,
   ⟨3,1,5,2,4⟩,
   ⟨3,2,1,4,5⟩,
   ⟨3,2,4,1,5⟩,
   ⟨3,2,4,5,1⟩,
   ⟨3,2,5,1,4⟩,
   ⟨3,4,1,5,2⟩,
   ⟨3,4,2,1,5⟩,
   ⟨3,4,2,5,1⟩,
   ⟨3,4,5,2,1⟩,
   ⟨3,5,1,4,2⟩,
   ⟨3,5,2,1,4⟩,
   ⟨3,5,2,4,1⟩,
   ⟨3,5,4,1,2⟩,
   ⟨4,1,2,5,3⟩,
   ⟨4,1,3,2,5⟩,
   ⟨4,1,3,5,2⟩,
   ⟨4,1,5,2,3⟩,
   ⟨4,2,1,3,5⟩,
   ⟨4,2,3,1,5⟩,
   ⟨4,2,3,5,1⟩,
   ⟨4,2,5,1,3⟩,
   ⟨4,3,1,2,5⟩,
   ⟨4,3,5,1,2⟩,
   ⟨4,5,1,3,2⟩,
   ⟨4,5,2,1,3⟩,
   ⟨4,5,2,3,1⟩,
   ⟨4,5,3,1,2⟩,
   ⟨5,1,2,4,3⟩,
   ⟨5,1,3,2,4⟩,
   ⟨5,1,3,4,2⟩,
   ⟨5,1,4,2,3⟩,
   ⟨5,2,1,3,4⟩,
   ⟨5,2,3,1,4⟩,
   ⟨5,2,3,4,1⟩,
   ⟨5,2,4,1,3⟩,
   ⟨5,3,1,2,4⟩,
   ⟨5,3,4,1,2⟩,
   ⟨5,4,1,2,3⟩]

private def enumerate : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap (fun x => (enumerate n (xs.erase x)).map (fun t => x::t))
private def pick : List Nat → List RankWord
  | [a,b,c,d,e] => let p : RankWord := ⟨a,b,c,d,e⟩; if admissible p then [p] else []
  | _ => []

def ray (p : RankWord) (h : Nat) : List Nat :=
  [(inside 0 p.r1 h).toNat,(inside p.r1 p.r2 h).toNat,
    (inside p.r2 p.r3 h).toNat,(inside p.r3 p.r4 h).toNat,
    (inside p.r4 p.r5 h).toNat,(inside p.r5 0 h).toNat]

def prefixColumn (p : RankWord) (h : Nat) : List Nat :=
  let v := ray p h
  (List.range 5).map (fun i => (v.take (i+1)).sum)

def differencesOK (p : RankWord) : Bool :=
  (List.range 5).all fun h =>
    let left := prefixColumn p h
    let right := prefixColumn p (h+1)
    (List.range 5).all fun i =>
      ((right[i]?.getD 0 : Nat) : Int)-(left[i]?.getD 0 : Nat) ==
        (if (ranks p)[i]?.getD 0 = h+1 then (-1 : Int) else 0)

def orientation (p : RankWord) : Int :=
  let v := ranks p
  let inversions := ((List.range 5).map fun i =>
    ((List.range 5).filter fun j => decide (i<j ∧ v[j]?.getD 0 < v[i]?.getD 0)).length).sum
  if inversions%2=0 then -1 else 1

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem catalog_exact : (enumerate 5 [1,2,3,4,5]).flatMap pick = catalog := by decide +kernel
theorem catalog_size : catalog.length = 66 := by decide
theorem catalog_nodup : catalog.Nodup := by decide +kernel
theorem catalog_valid : catalog.all admissible = true := by decide +kernel
theorem rays_in_hypersimplex :
    catalog.all (fun p => (List.range 6).all (fun h => (ray p h).sum == 3)) = true := by decide +kernel
theorem signed_unit_columns : catalog.all differencesOK = true := by decide +kernel
theorem orientation_counts :
    (catalog.filter (fun p => orientation p == 1)).length = 36 ∧
    (catalog.filter (fun p => orientation p == -1)).length = 30 := by decide +kernel

end FleetHelpers.SixAlcoved
