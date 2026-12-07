import ThresholdPairs
import RowSearch23
import ImplicitTwelve

namespace Erdos142Interval90.GeometricPair
open FourTermInterval FourTermInterval.Capped FourTermInterval.GroupedMask
open FourTermInterval.MaskCapacity.Width23 (baseValue partitions base_local)
open FourTermInterval.MaskCapacity.Width23.RowSearch (bounded bounded_sound longest)
open Erdos142Interval90.ImplicitTwelve (Supports)

def nearMask (board : Nat) := block board 45 22
def farMask (board : Nat) := block board 67 23

def nearCap (board : Nat) := min 13 (baseValue (nearMask board) partitions)
def farCap (board : Nat) := min 14 (baseValue (farMask board) partitions)

def side (fuel mask target : Nat) := bounded (fun w => longest w 7) target fuel mask

def extrema : List Nat := [6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,
  7744743,7744749,7744967,7769799]

/-- Lower endpoints affect the attempted thresholds. Correctness uses the successful upper certificates. -/
def lower (word : Nat) : Nat :=
  let slabs := (List.range 4).map (fun i => FourTermInterval.MaskCapacity.Table20.cap (block word i 20))
  let banks := extrema.map (fun reference => count (word &&& reference).testBit 0 23)
  (slabs ++ banks).foldl max 0

def packs (fuel board : Nat) : Bool :=
  ThresholdPairs.check 18 (side fuel (nearMask board)) (side fuel (farMask board)) 48
    (lower (nearMask board)) (nearCap board) (lower (farMask board)) (farCap board)

def oneGap (fuel board : Nat) : Bool :=
  ThresholdPairs.oneGap 18 (nearCap board) (farCap board) (side fuel (nearMask board)) (side fuel (farMask board))

private theorem limits {s : Nat → Bool} {board : Nat} (free : Free s 90) (support : Supports s board) :
    count s 45 22 ≤ nearCap board ∧ count s 67 23 ≤ farCap board := by
  have a : count s 45 22 ≤ baseValue (nearMask board) partitions :=
    block_of_local (base_local (nearMask board) partitions) free (by decide) (by decide)
      (fun i _ hi chosen => support i (by omega) chosen)
  have b : count s 67 23 ≤ baseValue (farMask board) partitions :=
    block_of_local (base_local (farMask board) partitions) free (by decide) (by decide)
      (fun i _ hi chosen => support i (by omega) chosen)
  exact ⟨Nat.le_min.mpr ⟨bound_sound ForwardCap44.all free 45 22 (by decide),a⟩,
    Nat.le_min.mpr ⟨bound_sound ForwardCap44.all free 67 23 (by decide),b⟩⟩

private theorem side_bounds {s : Nat → Bool} {board : Nat} (free : Free s 90) (support : Supports s board)
    (fuel : Nat) :
    (∀ k, side fuel (nearMask board) k = true → count s 45 22 ≤ k) ∧
    (∀ k, side fuel (farMask board) k = true → count s 67 23 ≤ k) := by
  constructor <;> intro k yes
  · exact block_of_local (bounded_sound _ _ _ _ yes) free (by decide) (by decide)
      (fun i _ hi chosen => support i (by omega) chosen)
  · exact block_of_local (bounded_sound _ _ _ _ yes) free (by decide) (by decide)
      (fun i _ hi chosen => support i (by omega) chosen)

theorem packed {s : Nat → Bool} {board : Nat} (free : Free s 90) (support : Supports s board)
    (fuel : Nat) (yes : packs fuel board = true) : count s 45 45 ≤ 18 := by
  obtain ⟨a,b⟩ := limits free support
  obtain ⟨l,r⟩ := side_bounds free support fuel
  have total := ThresholdPairs.sound 18 _ _ _ _ l r _ _ _ _ _ a b yes
  have split := count_append s 45 22 23
  change count s 45 45 = count s 45 22 + count s 67 23 at split
  omega

theorem oneGap_packed {s : Nat → Bool} {board : Nat} (free : Free s 90) (support : Supports s board)
    (fuel : Nat) (yes : oneGap fuel board = true) : count s 45 45 ≤ 18 := by
  obtain ⟨a,b⟩ := limits free support
  obtain ⟨l,r⟩ := side_bounds free support fuel
  have total := ThresholdPairs.oneGap_sound 18 _ _ _ _ _ _ a b l r yes
  have split := count_append s 45 22 23
  change count s 45 45 = count s 45 22 + count s 67 23 at split
  omega

#print axioms packed
#print axioms oneGap_packed
end Erdos142Interval90.GeometricPair
