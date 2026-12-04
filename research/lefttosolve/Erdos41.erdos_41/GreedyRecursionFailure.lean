module
public import Std

/-!
# An optimal five-term cubic-deadline prefix need not begin an optimal six-term prefix

The input rows are strictly increasing. The lists of sums below take triples in
nondecreasing index order and allow repeated indices, so repeated entries in
the resulting list are precisely nontrivial collisions. All finite checks use
kernel reduction.
-/

@[expose] public section
namespace Erdos41.OptimalParent

def pairSums : List Nat → List Nat
  | [] => []
  | a :: xs => (a :: xs).map (a + ·) ++ pairSums xs

def tripleSums : List Nat → List Nat
  | [] => []
  | a :: xs => (pairSums (a :: xs)).map (a + ·) ++ tripleSums xs

def fourChoices : List (Nat × Nat) :=
  (List.range 7).flatMap fun c =>
    ((List.range 16).filter fun d =>
      1 < c && c < d && decide (tripleSums [0,1,c,d]).Nodup).map (c, ·)

def fourPairs : List (Nat × Nat) :=
  [(4,13),(4,14),(4,15),(5,12),(6,14),(6,15)]

def fiveChoices : List (Nat × Nat × Nat) :=
  fourPairs.flatMap fun (c,d) =>
    ((List.range 30).filter fun e =>
      d < e && decide (tripleSums [0,1,c,d,e]).Nodup).map (c,d, ·)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- The caps at 15/64 for five terms are (0,1,6,15,29). -/
theorem cubic_caps :
    (List.range 5).map (fun i => 15 * (i+1)^3 / 64) = [0,1,6,15,29] := by decide

/-- All valid four-point prefixes obeying the first four caps. -/
theorem four_prefixes : fourChoices = fourPairs := by decide

/-- Exactly one five-point row meets all five caps.
Its fourth entry equals 15, so it attains 15/64. -/
theorem unique_five : fiveChoices = [(4,15,24)] := by decide

/-- The first extension of the unique optimizer ends at 60. -/
theorem first_extension :
    ((List.range 61).filter fun x =>
      24 < x && decide (tripleSums [0,1,4,15,24,x]).Nodup) = [60] := by decide

/-- A rival six-point row whose maximum normalized entry is 33/125. -/
theorem rival_six :
    (tripleSums [0,1,4,14,33,54]).Nodup ∧
    ([0,1,4,14,33,54] : List Nat).zipIdx.all
      (fun (a,i) => 125*a ≤ 33*(i+1)^3) = true ∧
    33 * 216 < 60 * 125 := by decide

end Erdos41.OptimalParent

#print axioms Erdos41.OptimalParent.four_prefixes
#print axioms Erdos41.OptimalParent.unique_five
#print axioms Erdos41.OptimalParent.first_extension
#print axioms Erdos41.OptimalParent.rival_six
