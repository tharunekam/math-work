"""Generate compact Lean data from a six-block packing and the complementary-line template."""
from pathlib import Path
import argparse,json
here=Path(__file__).resolve().parent
q=argparse.ArgumentParser();q.add_argument('packing',type=Path);q.add_argument('--out',type=Path,required=True);args=q.parse_args()
blocks=[sorted(map(int,l.split())) for l in args.packing.read_text().splitlines()]
local=json.loads((here/'templates.json').read_text())['templates']['3']
data=lambda rows:'[\n  '+',\n  '.join(str(r) for r in rows)+'\n]'
source="""import Std

/-! A direction packing on 66 points and a Steiner plane template with two
    complementary lines. All concrete checks use kernel reduction. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace MO460505.PositiveGluing

def blocks : List (List Nat) := BLOCKS

/-- Points 2*i and 2*i+1 are the two representatives of local direction i;
    point 12 is the root. -/
def localPlane : List (List Nat) := LOCAL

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
    blocks.length = NB ∧ blocks.all validBlock = true ∧ distinctPairs 67 blocks = true := by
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
    ambientLines.length = NL ∧
    (ambientLines.flatMap (pairCodes 134)).length = NP ∧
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
"""
args.out.write_text(source.replace('BLOCKS',data(blocks)).replace('LOCAL',data(local)).replace('NB',str(len(blocks))).replace('NL',str(66+20*len(blocks))).replace('NP',str(3*(66+20*len(blocks)))))
