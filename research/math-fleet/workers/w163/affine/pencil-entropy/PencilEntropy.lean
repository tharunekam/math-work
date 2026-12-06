import Lean

namespace W163PencilEntropy

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def bx (a b : Bool) : Bool := if a then !b else b
def tri (a b c : Bool) : Bool := bx (bx a b) c

def constFaces (ab ac ad bc bd cd t : Bool) : Prop :=
  tri ab ac bc = t ∧ tri ab ad bd = t ∧
  tri ac ad cd = t ∧ tri bc bd cd = t

-- Direct mechanism in the analytic two-deviation proof.
-- If only one edge of an all-one plane is altered to break sign one,
-- the paired plane with its opposite within-pair edge zero has sign zero.
theorem one_block_cannot_repair (e : Bool)
    (h : ¬ constFaces e true true true true true true) :
    constFaces false true true true true e false := by
  cases e with
  | false => decide
  | true => exact False.elim (h (by decide))

-- Canonical local model: F_2^3 numbered 0..7 by binary coordinates.
-- Edges grouped by the seven direction planes, lexicographic within each.
def bit (g j : Nat) : Bool := (g / (2 ^ j)) % 2 == 1

def edge (g a b : Nat) : Bool :=
  match min a b, max a b with
  | 1, 2 => bit g 0
  | 1, 3 => bit g 1
  | 2, 3 => bit g 2
  | 1, 4 => bit g 3
  | 1, 5 => bit g 4
  | 4, 5 => bit g 5
  | 1, 6 => bit g 6
  | 1, 7 => bit g 7
  | 6, 7 => bit g 8
  | 2, 4 => bit g 9
  | 2, 6 => bit g 10
  | 4, 6 => bit g 11
  | 2, 5 => bit g 12
  | 2, 7 => bit g 13
  | 5, 7 => bit g 14
  | 3, 4 => bit g 15
  | 3, 7 => bit g 16
  | 4, 7 => bit g 17
  | 3, 5 => bit g 18
  | 3, 6 => bit g 19
  | 5, 6 => bit g 20
  | _, _ => false

def graphTri (g a b c : Nat) : Bool :=
  tri (edge g a b) (edge g a c) (edge g b c)

def survives (g a b c d : Nat) (t : Bool) : Bool :=
  (graphTri g a b c == t) && (graphTri g a b d == t) &&
  (graphTri g a c d == t) && (graphTri g b c d == t)

-- Canonical nonzero syndrome: only direction {0,1,2,3} has sign one.
def suppressed (g : Nat) : Bool :=
  !(survives g 0 1 2 3 true ||
    survives g 4 5 6 7 true ||
    survives g 0 1 4 5 false ||
    survives g 2 3 6 7 false ||
    survives g 0 1 6 7 false ||
    survives g 2 3 4 5 false ||
    survives g 0 2 4 6 false ||
    survives g 1 3 5 7 false ||
    survives g 0 2 5 7 false ||
    survives g 1 3 4 6 false ||
    survives g 0 3 4 7 false ||
    survives g 1 2 5 6 false ||
    survives g 0 3 5 6 false ||
    survives g 1 2 4 7 false)

def reference : Nat := 2097144

def replaceBlock (i z : Nat) : Nat :=
  if i == 0 then reference + z
  else reference - 7 * 8 ^ i + z * 8 ^ i

def oneBlockCases : List Nat :=
  (List.range 7).flatMap (fun i => (List.range 8).map (replaceBlock i))

def deviations (g : Nat) : Nat :=
  ((List.range 7).filter (fun i =>
    (g / 8 ^ i) % 8 != (if i == 0 then 0 else 7))).length

theorem canonical_complement_not_suppressed :
    suppressed reference = false := by decide

-- All 56 bounded cases including unchanged reference.  This is not
-- the full 21-bit enumeration or its conditional count table.
theorem canonical_one_block_obstruction :
    oneBlockCases.all (fun g => !suppressed g) = true := by decide

theorem canonical_two_block_sharpness :
    suppressed 1048571 = true ∧ deviations 1048571 = 2 := by decide

-- Exact arithmetic certificate for the externally computed maxima.
-- This checks the inequalities, not the exhaustive derivation of maxima.
def caps0 : List (Nat × Nat) :=
  [(0,4958461480601338064793),(1,3244671238169901198708),(2,2313044124097479763284),(3,1746337249150098141600),(4,1331602520719432089600),(5,1182494395501549977600),(6,1060127645511203942400),(7,943380720149456280744)]
def caps1 : List (Nat × Nat) :=
  [(0,0),(1,0),(2,980910313694304000000),(3,1023070670454935872000),(4,1190293121778003600000),(5,1344613610694627772800),(6,1379233437259898448000),(7,1332853412744612880000)]

theorem zero_syndrome_ratios :
    caps0.all (fun x => decide (x.2 * 6 ^ x.1 ≤ 1257^7 * 5 ^ x.1)) = true := by decide

theorem nonzero_syndrome_ratios :
    caps1.all (fun x => decide (x.2 * 6 ^ x.1 * 28 ≤ 1257^7 * 5 ^ x.1 * 27)) = true := by decide

theorem strict_joint_conflict :
    (1379233437259898448000 : Nat) < 1150^3 * 1059^4 := by decide

end W163PencilEntropy

#print axioms W163PencilEntropy.one_block_cannot_repair
#print axioms W163PencilEntropy.canonical_complement_not_suppressed
#print axioms W163PencilEntropy.canonical_one_block_obstruction
#print axioms W163PencilEntropy.canonical_two_block_sharpness
#print axioms W163PencilEntropy.zero_syndrome_ratios
#print axioms W163PencilEntropy.nonzero_syndrome_ratios
#print axioms W163PencilEntropy.strict_joint_conflict
