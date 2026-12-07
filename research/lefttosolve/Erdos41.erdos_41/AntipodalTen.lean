module
prelude
public import SparseTripleHash

@[expose] public section
namespace Erdos41.AntipodalTen

/-- The p=11 instance in discrete-log order; index j+5 is the opposite of j. -/
def row : List Nat := [4160,188800,16577,213441,21058,221826,37187,209411,12548,204932]

def pairs : List Nat :=
  row.flatMap (fun a => (row.filter (fun b => decide (a≤b))).map (fun b => a+b))

def multiplicity (d : Nat) : Nat :=
  (pairs.filter (fun s => pairs.contains (s+d))).length

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem ordinary : PrefixTransplant.B3 (fun x => x∈row) :=
  SparseTripleHash.b3_of_pass row (fun x => x % 2044) (by decide +kernel)

/-- The five disjoint pairs cover the whole row and their sums are consecutive. -/
theorem matching : (row.take 5).zipWith Nat.add (row.drop 5) =
    [225986,225987,225988,225989,225990] := by decide +kernel

/-- Count all unordered pair sums, including diagonals, at every displacement 0..15. -/
theorem profile : (List.range 16).map multiplicity =
    [55,4,3,2,1,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

end Erdos41.AntipodalTen
#print axioms Erdos41.AntipodalTen.ordinary
#print axioms Erdos41.AntipodalTen.matching
#print axioms Erdos41.AntipodalTen.profile
