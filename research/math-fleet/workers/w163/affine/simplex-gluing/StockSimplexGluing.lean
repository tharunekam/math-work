import Lean

namespace W163.SimplexGluing

set_option maxHeartbeats 2000000

theorem thetaLocalDegrees (a b c : Nat)
    (hab : a + b = 0 ∨ a + b = 2)
    (hac : a + c = 0 ∨ a + c = 2)
    (hbc : b + c = 0 ∨ b + c = 2) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨
    (a = 2 ∧ b = 0 ∧ c = 0) ∨
    (a = 0 ∧ b = 2 ∧ c = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 2) ∨
    (a = 1 ∧ b = 1 ∧ c = 1) := by
  omega

theorem thetaBoundaryCount (e i b : Nat)
    (hdegree : 2 * e = 2 * i + 3 * b)
    (hcycle : e + 1 = i + b + 2) : b = 2 := by
  omega

theorem sharedDiagonal (a b c x y z : Bool) :
    ((a || b) && (a || c) && (b || c)) = true →
    ((x || y) && (x || z) && (y || z)) = true →
    ((a && x) || (b && y) || (c && z)) = true := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide

theorem cycleAttachBudget (n ell s d : Nat)
    (hn : n = ell + s) (hl : 5 ≤ ell) (hd : 3 * d ≤ s) :
    3 * (d + 1) + 2 ≤ n := by
  omega

def pairSums : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (Nat.xor x) ++ pairSums xs

theorem blockDifferences :
    (pairSums [0, 1, 3, 7, 15]).filter
      (fun x => (pairSums [0, 1, 5, 10, 8]).contains x) = [1, 15, 2, 4, 8] := by
  decide

theorem disjointQuotientVertices :
    ([1, 3, 7] : List Nat).filter
      (fun x => ([2, 5, 4] : List Nat).contains x) = [] := by
  decide

def xorSums : List Nat → List Nat
  | [] => [0]
  | x :: xs => let old := xorSums xs; old ++ old.map (Nat.xor x)

theorem blockBases :
    xorSums [1, 3, 7] = [0, 7, 3, 4, 1, 6, 2, 5] ∧
    xorSums [2, 5, 4] = [0, 4, 5, 1, 2, 6, 7, 3] := by
  decide

#print axioms thetaLocalDegrees
#print axioms thetaBoundaryCount
#print axioms sharedDiagonal
#print axioms cycleAttachBudget
#print axioms blockDifferences
#print axioms disjointQuotientVertices
#print axioms blockBases
end W163.SimplexGluing
