import E1052Session9464.Streaming.WalkFold
import E1052Session9464.Streaming.Floors

/-!
# Literal equality for streaming H3 pruning floors

Original numerical verifier: witeg4, d425, ced9, and the inherited contributors.
Exact streaming bridge: sess-20261214-0558-9464.

This module changes only how the candidates are traversed and their charged
floors accumulated. Its final theorem identifies the literal original Fraction,
without a rational-equivalence relation or additional hypotheses.
-/

namespace E1052Session9464.Streaming

open WitegForest WitegRejectedHorizon WitegStrictPools WitegRawProducts

/-- One floor for every original tag, retaining order and duplicate entries. -/
def initialFloors (c : Config) (L : Nat) (t : List Nat) (k : Nat) : List Pair :=
  t.map fun q => (q, min (L * 2^k) (defaultFloor c L q))

/-- The original ordered ceiling product, evaluated from the accumulated floors. -/
def finishFloors (L : Nat) (floors : List Pair) : Fraction :=
  (floors.map fun entry =>
    ceiling (max L (max (2*entry.1-1) entry.2))).foldl raw Fraction.one

/-- Stream candidates into the small ordered floor accumulator.
The forcing continuation runs before every subsequent traversal step. -/
def shortRawStream (F : Nat → Nat → Bool) (c : Config)
    (L : Nat) (t : List Nat) (k : Nat) : Fraction :=
  forcePairs (initialFloors c L t k) fun start =>
    forcePairs
      (slabFold forcePairs F c L t k (floorStep t) start)
      fun finish => finishFloors L finish

/-- Literal equality with the inherited evaluator for arbitrary inputs. -/
theorem shortRaw_stream_eq (F : Nat → Nat → Bool) (c : Config)
    (L : Nat) (t : List Nat) (k : Nat) :
    shortRawStream F c L t k = WitegHotRun.shortRaw F c L t k := by
  simp only [shortRawStream, forcePairs_eq]
  rw [slabFold_eq forcePairs (fun xs next => forcePairs_eq xs next)]
  unfold initialFloors
  rw [floorFold_eq]
  simp only [finishFloors, List.map_map, Function.comp_def,
    WitegHotRun.shortRaw, forcePairs_eq]

end E1052Session9464.Streaming
