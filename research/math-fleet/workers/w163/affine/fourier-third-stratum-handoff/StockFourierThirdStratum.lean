import Lean

namespace W163.FourierThirdStratum

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Kernel-only candidates; the hosted checker is still required.
def dot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, a, b => (((a % 2 == 1) && (b % 2 == 1)) ^^ dot n (a / 2) (b / 2))

def xorMask : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if ((a % 2 == 1) ^^ (b % 2 == 1)) then 1 else 0) + 2 * xorMask n (a / 2) (b / 2)

def seed : List Nat := [1,2,4,7,8]

def missingPair (d : Nat) (S : List Nat) (u v : Nat) : Bool :=
  (u != 0) && (v != 0) && (u != v) && S.all (fun s => dot d s u || dot d s v)

def planeCount (d : Nat) (S : List Nat) : Nat :=
  ((List.range (2^d)).foldl (fun acc u =>
    acc + ((List.range (2^d)).filter (missingPair d S u)).length) 0) / 6

def extraCounts (x : Nat) : List Nat :=
  ((List.range 16).filter (fun z => (z != 0) && !((x :: seed).contains z))).map
    (fun z => planeCount 4 (z :: x :: seed))

def pairCount (S : List Nat) (s : Nat) : Nat :=
  S.foldl (fun acc u => acc + (S.filter (fun v => decide (u < v) && (xorMask 4 u v == s))).length) 0

theorem seed_count : planeCount 4 seed = 10 := by decide
theorem even_three : extraCounts 3 = [3,3,4,4,4,4,5,5,4] := by decide
theorem even_nine : extraCounts 9 = [4,4,4,5,5,5,5,5,5] := by decide
theorem even_fifteen : extraCounts 15 = [4,4,4,5,5,5,5,5,5] := by decide

theorem unique_pair_sums :
    pairCount seed 9 = 1 ∧
    pairCount (3 :: seed) 1 = 1 ∧
    pairCount (9 :: seed) 1 = 1 ∧
    pairCount (15 :: seed) 7 = 1 := by decide

def zCount : Nat → Nat
  | 0 => 1
  | n+1 => 3^n - zCount n

def uCount (n : Nat) : Nat := (3^n-zCount n)/3

def extraExclusion (d t l : Nat) : Nat :=
  3^(d-t-l) * zCount (t+l) -
    6 * 3^(d-3-l) * (if (t == 0) || (t == 3) then zCount l else uCount l)

def d5Exclusions : List Nat :=
  (List.range 4).flatMap (fun t =>
    ((List.range 3).filter (fun l => decide (2 ≤ t+l) && ((t != 3) || (l != 0)))).map
      (fun l => extraExclusion 5 t l))

theorem d5_min_exclusion :
    (d5Exclusions.all (fun x => decide (36 ≤ x))) = true := by decide

-- Exact arithmetic checks for the first two fiber sizes.
theorem d5_compare_small :
    (51*1*1-1 : Nat) < 60*1*1-6*1 ∧
    (51*2*2-2 : Nat) < 60*2*2-6*2 := by decide

#print axioms seed_count
#print axioms even_three
#print axioms even_nine
#print axioms even_fifteen
#print axioms unique_pair_sums
#print axioms d5_min_exclusion
#print axioms d5_compare_small
end W163.FourierThirdStratum
