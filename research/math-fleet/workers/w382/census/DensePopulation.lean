import TwoEndedTileScore
import PhysicalSuffixSearch
import PackedFree
import RangedCatalogue

namespace Erdos142Interval90.DensePopulation
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped
open FourTermInterval.AvailabilityCatalogue FourTermInterval.GroupedMask

/-- Two-ended blocks of at most twenty on the 90 original sites. -/
def longTiles (right : Bool) (n : Nat) : List Nat :=
  if right then [n-80,min 20 (n-60),min 20 (n-40),min 20 (n-20),min 20 n]
  else [min 20 n,min 20 (n-20),min 20 (n-40),min 20 (n-60),n-80]

theorem longTiles_sum (right : Bool) (n : Nat) : (longTiles right n).sum = n := by
  cases right <;> simp [longTiles] <;> omega

theorem longTiles_width (right : Bool) (n : Nat) (fits : n ≤ 90)
    (k : Nat) (member : k ∈ longTiles right n) : k ≤ 20 := by
  cases right <;> simp [longTiles] at member <;> omega

def longScore (cap : Nat → Nat) (right : Bool) (j n banned : Nat) : Nat :=
  cost cap (available 90 banned) j (longTiles right n)

theorem longScore_valid {cap : Nat → Nat} (oracle : Oracle 20 cap) (right : Bool) :
    ValidScore 90 (longScore cap right) :=
  masked_valid oracle (longTiles right) (fun n _ => longTiles_sum right n)
    (fun n fits k member => longTiles_width right n fits k member)

def Safe (population : Nat) (words : List Nat) : Prop := ∀ {s : Nat → Bool},
  Free s 90 → count s 0 45 = population → mask s 0 45 ∈ words → count s 0 90 ≤ 40

theorem safe_append {p : Nat} {a b : List Nat} (l : Safe p a) (r : Safe p b) : Safe p (a++b) := by
  intro s free size member
  rcases List.mem_append.mp member with left | right
  · exact l free size left
  · exact r free size right

theorem safe_checked {p : Nat} {words : List Nat} {weight : Nat → Nat → Nat → Nat}
    (small : p ≤ 40) (valid : ValidScore 90 weight) (table : Nat → List (ForwardCapped.Rule 90))
    (checked : words.all (SuffixSearch.rightCheck weight table p) = true) : Safe p words := by
  intro s free size member
  exact SuffixSearch.right_bound free rfl size small valid table (List.all_eq_true.mp checked _ member)

theorem cover_key {p key needed blocked : Nat} {words : List Nat}
    {score : Nat → Nat → Nat → Nat} (bounded : ValidScore 45 score)
    (table : Nat → List (ForwardCapped.Rule 45)) (small : key < 4096)
    (balance : count key.testBit 0 12 + needed = p)
    (bans : PrefixCatalogue.bans table key 12 = blocked)
    (checked : classify score words.contains table 33 12 key blocked key needed = true) :
    RangedCatalogue.Cover 45 12 p key (key+1) words := by
  apply RangedCatalogue.single
  intro s free origin size
  have included : words.contains (mask s 0 45) = true := by
    apply accept_prefix (needed := needed) (remaining := 33) (accept := words.contains)
      bounded table (by decide) small balance ?_ free origin size
    rw [bans]
    exact checked
  simpa using included

theorem full {p : Nat} {words : List Nat} (cover : RangedCatalogue.Cover 45 12 p 0 4096 words)
    (safe : Safe p words) {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = p) :
    count s 0 90 ≤ 40 := by
  have half : Free s 45 := by
    intro a d positive inside h0 h1 h2 h3
    exact free a d positive (by omega) h0 h1 h2 h3
  exact safe free size (RangedCatalogue.complete cover s half size)

end Erdos142Interval90.DensePopulation
