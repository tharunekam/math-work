import PackedWindow
import TwoBlockCensus

namespace Erdos142Interval90.SparseCentral
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.TruthColumns

def possibleFronts (k : Nat) : List Nat :=
  (List.range (2^12)).filter (fun w => decide (count w.testBit 0 12 = k))

theorem front_mem (s : Nat → Bool) {k : Nat} (size : count s 0 12 = k) :
    mask s 0 12 ∈ possibleFronts k := by
  unfold possibleFronts
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (mask_bounded s 0 12), ?_⟩
  apply decide_eq_true
  rw [←size]
  apply count_agree
  intro i _ hi
  simpa only [Nat.zero_add] using mask_testBit s 0 12 i (by omega)

def extensions (fronts : List Nat) (tail : Nat) : List Nat :=
  (fronts.map (fun u => u + 4096*tail)).filter (fun w => PackedFree.check 45 w)

def Cover (fronts tails declared : List Nat) : Prop :=
  ∀ t ∈ tails, ∀ u ∈ fronts, PackedFree.check 45 (u+4096*t) = true → u+4096*t ∈ declared

theorem Cover.checked {fronts tails declared : List Nat}
    (result : tails.flatMap (extensions fronts) = declared) : Cover fronts tails declared := by
  intro t member u allowed free
  rw [←result]
  apply List.mem_flatMap.mpr
  refine ⟨t, member, ?_⟩
  unfold extensions
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,allowed,rfl⟩,free⟩

theorem Cover.append {fronts a b x y : List Nat} (l : Cover fronts a x) (r : Cover fronts b y) :
    Cover fronts (a++b) (x++y) := by
  intro t mem u allowed ok
  rcases List.mem_append.mp mem with first | last
  · exact List.mem_append.mpr (Or.inl (l t first u allowed ok))
  · exact List.mem_append.mpr (Or.inr (r t last u allowed ok))

theorem present {s : Nat → Bool} (free : Free s 45) {fronts tails declared : List Nat}
    (front : mask s 0 12 ∈ fronts) (tail : mask s 12 33 ∈ tails) (cover : Cover fronts tails declared) :
    mask s 0 45 ∈ declared := by
  have split : mask s 0 45 = mask s 0 12 + 4096 * mask s 12 33 := PrefixCatalogue.mask_append s 0 12 33
  have legal := PackedWindow.passes free
  rw [split] at legal ⊢
  exact cover _ tail _ front legal

theorem last_free {s : Nat → Bool} (free : Free s 45) : Free (fun i => s (12+i)) 33 := by
  intro a d pos room p0 p1 p2 p3
  exact free (12+a) d pos (by omega) p0
    (by simpa only [Nat.add_assoc] using p1)
    (by simpa only [Nat.add_assoc] using p2)
    (by simpa only [Nat.add_assoc] using p3)

theorem right_free {s : Nat → Bool} (free : Free s 90) : Free (fun i => s (45+i)) 45 := by
  intro a d pos room p0 p1 p2 p3
  exact free (45+a) d pos (by omega) p0
    (by simpa only [Nat.add_assoc] using p1)
    (by simpa only [Nat.add_assoc] using p2)
    (by simpa only [Nat.add_assoc] using p3)

end Erdos142Interval90.SparseCentral
