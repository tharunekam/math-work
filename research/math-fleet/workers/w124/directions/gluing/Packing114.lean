import Std

/-! A direction packing on 66 points and a Steiner plane template with two
    complementary lines. All concrete checks use kernel reduction. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace MO460505.PositiveGluing

def blocks : List (List Nat) := [
  [1, 2, 5, 14, 15, 39],
  [2, 3, 6, 30, 31, 40],
  [3, 4, 7, 20, 21, 41],
  [4, 5, 8, 33, 34, 42],
  [5, 6, 9, 21, 22, 43],
  [6, 7, 10, 14, 44, 45],
  [7, 8, 11, 27, 28, 46],
  [8, 9, 12, 38, 47, 48],
  [9, 10, 13, 15, 16, 49],
  [1, 10, 11, 32, 33, 50],
  [2, 11, 12, 19, 20, 51],
  [3, 12, 13, 22, 23, 52],
  [1, 4, 13, 18, 19, 53],
  [1, 3, 8, 36, 37, 54],
  [2, 4, 9, 25, 26, 55],
  [3, 5, 10, 26, 27, 56],
  [4, 6, 11, 37, 38, 57],
  [5, 7, 12, 31, 32, 58],
  [6, 8, 13, 24, 25, 59],
  [1, 7, 9, 23, 24, 60],
  [2, 8, 10, 17, 18, 61],
  [3, 9, 11, 34, 35, 62],
  [4, 10, 12, 28, 29, 63],
  [5, 11, 13, 29, 30, 64],
  [1, 6, 12, 16, 17, 65],
  [2, 7, 13, 35, 36, 66],
  [1, 21, 30, 42, 46, 47],
  [1, 29, 34, 58, 61, 66],
  [1, 38, 45, 55, 62, 64],
  [1, 22, 27, 40, 49, 63],
  [1, 20, 28, 43, 48, 56],
  [1, 26, 35, 41, 51, 59],
  [1, 25, 31, 44, 52, 57],
  [2, 22, 42, 45, 53, 65],
  [2, 44, 47, 54, 56, 58],
  [2, 34, 37, 46, 60, 63],
  [2, 29, 38, 43, 50, 59],
  [2, 16, 24, 27, 41, 64],
  [2, 21, 33, 48, 52, 62],
  [2, 23, 28, 32, 49, 57],
  [3, 33, 44, 53, 59, 66],
  [3, 28, 39, 47, 55, 61],
  [3, 18, 45, 46, 48, 50],
  [3, 15, 25, 32, 60, 65],
  [3, 17, 43, 49, 51, 64],
  [3, 14, 19, 24, 29, 57],
  [3, 16, 38, 42, 58, 63],
  [4, 23, 30, 35, 39, 54],
  [4, 14, 27, 43, 58, 65],
  [4, 15, 17, 47, 50, 62],
  [4, 31, 45, 51, 60, 66],
  [4, 22, 32, 44, 48, 64],
  [4, 16, 40, 52, 56, 59],
  [4, 24, 36, 46, 49, 61],
  [5, 24, 28, 37, 50, 51],
  [5, 46, 57, 59, 62, 65],
  [5, 17, 35, 40, 48, 55],
  [5, 16, 19, 25, 45, 54],
  [5, 18, 20, 38, 49, 52],
  [5, 23, 41, 44, 61, 63],
  [6, 36, 41, 48, 53, 60],
  [6, 23, 27, 42, 51, 62],
  [6, 19, 33, 56, 63, 64],
  [6, 20, 26, 32, 34, 47],
  [6, 15, 18, 28, 35, 58],
  [6, 49, 50, 54, 55, 66],
  [7, 18, 25, 43, 62, 63],
  [7, 29, 47, 51, 52, 65],
  [7, 15, 26, 33, 38, 54],
  [7, 17, 37, 39, 53, 56],
  [7, 19, 30, 34, 49, 59],
  [7, 42, 50, 57, 61, 64],
  [8, 26, 40, 58, 60, 64],
  [8, 15, 30, 51, 53, 63],
  [8, 16, 20, 22, 57, 66],
  [8, 32, 39, 43, 45, 52],
  [8, 14, 21, 23, 55, 56],
  [8, 29, 31, 41, 49, 62],
  [8, 19, 35, 44, 50, 65],
  [9, 14, 31, 36, 50, 63],
  [9, 27, 37, 45, 59, 61],
  [9, 28, 52, 53, 54, 64],
  [9, 33, 39, 51, 57, 58],
  [9, 17, 20, 29, 44, 46],
  [9, 19, 32, 40, 41, 42],
  [9, 18, 30, 56, 65, 66],
  [10, 22, 25, 38, 39, 46],
  [10, 20, 31, 42, 54, 59],
  [10, 19, 23, 37, 48, 66],
  [10, 30, 41, 52, 55, 58],
  [10, 24, 35, 43, 47, 53],
  [10, 21, 34, 36, 64, 65],
  [11, 14, 17, 26, 52, 66],
  [11, 15, 22, 31, 56, 61],
  [11, 21, 25, 49, 53, 58],
  [11, 16, 18, 44, 55, 60],
  [11, 24, 39, 48, 63, 65],
  [11, 23, 36, 40, 45, 47],
  [12, 15, 41, 43, 46, 66],
  [12, 27, 34, 53, 55, 57],
  [12, 18, 21, 24, 40, 54],
  [12, 35, 42, 49, 56, 60],
  [12, 26, 30, 37, 44, 62],
  [13, 21, 26, 45, 57, 63],
  [13, 31, 33, 37, 43, 55],
  [13, 14, 32, 46, 51, 54],
  [13, 20, 27, 39, 50, 60],
  [13, 28, 34, 38, 40, 44],
  [16, 23, 26, 31, 46, 53],
  [17, 22, 28, 30, 33, 36],
  [17, 19, 21, 27, 31, 38],
  [14, 20, 25, 33, 35, 61],
  [14, 18, 22, 37, 41, 47],
  [16, 21, 29, 32, 35, 37]
]

/-- Points 2*i and 2*i+1 are the two representatives of local direction i;
    point 12 is the root. -/
def localPlane : List (List Nat) := [
  [0, 1, 12],
  [0, 2, 4],
  [0, 3, 11],
  [0, 5, 7],
  [0, 6, 8],
  [0, 9, 10],
  [1, 2, 6],
  [1, 3, 5],
  [1, 4, 10],
  [1, 7, 8],
  [1, 9, 11],
  [2, 3, 12],
  [2, 5, 9],
  [2, 7, 11],
  [2, 8, 10],
  [3, 4, 8],
  [3, 6, 9],
  [3, 7, 10],
  [4, 5, 12],
  [4, 6, 11],
  [4, 7, 9],
  [5, 6, 10],
  [5, 8, 11],
  [6, 7, 12],
  [8, 9, 12],
  [10, 11, 12]
]

def pairCodes (base : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (fun y => base * x + y) ++ pairCodes base xs

def increasingAfter (previous : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (previous < x) && increasingAfter x xs

def increasing : List Nat → Bool
  | [] => true
  | x :: xs => increasingAfter x xs

/-- Bit k is set precisely when pair code k has already been encountered. -/
def insertCodes (used : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => !used.testBit k && insertCodes (used ||| (1 <<< k)) ks

def distinctPairs (base : Nat) (rows : List (List Nat)) : Bool :=
  insertCodes 0 (rows.flatMap (pairCodes base))

def sameCoverage (lhs rhs : List Nat) : Bool :=
  lhs.length == rhs.length && rhs.all (fun wanted => lhs.any (fun k => k == wanted))

def part (block : List Nat) : List Nat := block.filter (fun x => decide (x ≤ 13))

def validBlock (block : List Nat) : Bool :=
  block.length == 6 && increasing block &&
  block.all (fun x => decide (1 ≤ x ∧ x ≤ 66)) && ((part block).length == 0 || (part block).length == 1 || (part block).length == 3)

def rootPairs : List (List Nat) :=
  (List.range 6).map fun i => [2*i,2*i+1,12]

theorem concreteDirectionPacking :
    blocks.length = 114 ∧ blocks.all validBlock = true ∧ distinctPairs 67 blocks = true := by
  decide +kernel

theorem insertCodes_sound (keys : List Nat) (used : Nat)
    (h : insertCodes used keys = true) :
    keys.Nodup ∧ ∀ k ∈ keys, used.testBit k = false := by
  induction keys generalizing used with
  | nil => simp
  | cons k ks ih =>
    simp only [insertCodes, Bool.and_eq_true] at h
    obtain ⟨hn, excludes⟩ := ih _ h.2
    have fresh : used.testBit k = false := by
      cases hb : used.testBit k <;> simp_all
    have absent : k ∉ ks := by
      intro hk
      have impossible := excludes k hk
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at impossible
      simp at impossible
    refine ⟨List.nodup_cons.mpr ⟨absent, hn⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hhead | htail
    · simpa [hhead] using fresh
    · have bits := excludes x htail
      rw [Nat.testBit_or] at bits
      exact (Bool.or_eq_false_iff.mp bits).1

theorem noRepeatedDirectionPair : (blocks.flatMap (pairCodes 67)).Nodup :=
  (insertCodes_sound _ 0 concreteDirectionPacking.2.2).1

#print axioms noRepeatedDirectionPair

theorem projectedPairCoverage :
    sameCoverage ((blocks.map part).flatMap (pairCodes 67)) (pairCodes 67 (List.range' 1 13)) = true := by
  decide +kernel

theorem templateCoversEveryLocalPair :
    sameCoverage (localPlane.flatMap (pairCodes 13)) (pairCodes 13 (List.range 13)) = true ∧
    rootPairs.all (fun l => localPlane.contains l) = true ∧
    localPlane.contains [0,2,4] = true ∧ localPlane.contains [1,3,5] = true := by
  decide +kernel

/-- Non-root point above direction d with binary label s. -/
def signedPoint (d s : Nat) : Nat := 2*d-1+s

def transport (block : List Nat) (i : Nat) : Nat :=
  signedPoint (block[i/2]?.getD 0) (i%2)

def ambientLines : List (List Nat) :=
  ((List.range' 1 66).map fun d => [0,signedPoint d 0,signedPoint d 1]) ++
  blocks.flatMap fun b => (localPlane.filter (fun l => !(l.any (fun i => i == 12)))).map
    (fun l => l.map (transport b))

def externalLines (s : Nat) : List (List Nat) :=
  ((blocks.map part).filter (fun l => l.length == 3)).map (fun l => l.map (fun d => signedPoint d s))

def externalClosed (s : Nat) : Bool :=
  let lines := externalLines s
  let points := (List.range' 1 13).map fun d => signedPoint d s
  sameCoverage (lines.flatMap (pairCodes 134)) (pairCodes 134 points) &&
    lines.all (fun l => ambientLines.any (fun row => row == l))

theorem concreteAmbientPacking :
    ambientLines.length = 2346 ∧
    (ambientLines.flatMap (pairCodes 134)).length = 7038 ∧
    distinctPairs 134 ambientLines = true := by
  decide +kernel

theorem noRepeatedAmbientPair : (ambientLines.flatMap (pairCodes 134)).Nodup :=
  (insertCodes_sound _ 0 concreteAmbientPacking.2.2).1

theorem bothExternalSystems : externalClosed 0 = true ∧ externalClosed 1 = true := by
  decide +kernel

#print axioms concreteAmbientPacking
#print axioms noRepeatedAmbientPair
#print axioms bothExternalSystems

#print axioms concreteDirectionPacking
#print axioms projectedPairCoverage
#print axioms templateCoversEveryLocalPair

end MO460505.PositiveGluing
