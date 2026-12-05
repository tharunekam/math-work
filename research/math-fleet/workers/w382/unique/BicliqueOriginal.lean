import BicliqueCover
import UniquePacking
import ParityJoin

namespace Erdos142Interval90.BicliqueOriginal

open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.BicliqueCover
open Erdos142Interval90.ParityJoin

/-- One verified mixed progression makes this pair of odd positions incompatible. -/
def blockedPair (fixed i j : Nat) (r : Row) : Bool :=
  legal 90 0 r && (decide (r.f₀ < 45 ∧ r.f₁ < 45) &&
    ((fixed.testBit r.f₀ && fixed.testBit r.f₁) &&
      decide ((r.g₀ = 2*i ∧ r.g₁ = 2*j+1) ∨ (r.g₁ = 2*i ∧ r.g₀ = 2*j+1))))

/-- The rows are optional witnesses. Fewer valid rows enlarge the allowed neighborhoods. -/
def neighbors (fixed : Nat) (rows : List Row) (i : Nat) : Nat :=
  mask (fun j => rows.all (fun r => !(blockedPair fixed i j r))) 0 22

theorem selected_pair_compatible {s : Nat → Bool} {fixed : Nat} (free : Free s 90)
    (fixedMask : mask (fun k => s (2*k)) 0 45 = fixed) (rows : List Row)
    (i : Nat) (j : Nat) (small : j < 22) (l : s (2*(2*i)+1) = true)
    (rgt : s (2*(2*j+1)+1) = true) : (neighbors fixed rows i).testBit j = true := by
  unfold neighbors
  rw [mask_testBit _ 0 22 j small, Nat.zero_add]
  apply List.all_eq_true.mpr
  intro r _
  cases h : blockedPair fixed i j r with
  | false => rfl
  | true =>
    simp only [blockedPair, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨legalRow, ⟨f₀, f₁⟩, ⟨b₀, b₁⟩, order⟩ := h
    have a := (UniquePacking.even_bit fixedMask f₀).trans b₀
    have b := (UniquePacking.even_bit fixedMask f₁).trans b₁
    rcases order with ⟨p,q⟩ | ⟨p,q⟩
    · apply False.elim (cannot_cover legalRow free a b _ _)
      · simpa only [p] using l
      · simpa only [q] using rgt
    · apply False.elim (cannot_cover legalRow free a b _ _)
      · simpa only [q] using rgt
      · simpa only [p] using l

private theorem parity_cut {s : Nat → Bool} {n w p : Nat} (free : Free s n)
    (room : ∀ j < w, 2*j+p < n) : Free (fun i => s (2*i+p)) w := by
  intro a d hd hi h0 h1 h2 h3
  have inside := room (a+3*d) hi
  apply free (2*a+p) (2*d) (by omega) (by omega) h0
  · simpa only [show 2*a+p+2*d = 2*(a+d)+p by omega] using h1
  · simpa only [show 2*a+p+2*(2*d) = 2*(a+2*d)+p by omega] using h2
  · simpa only [show 2*a+p+3*(2*d) = 2*(a+3*d)+p by omega] using h3

/-- Composition of a fixed-even biclique certificate with the full original progression predicate. -/
theorem original_upper {s : Nat → Bool} {fixed full b : Nat} {capL capR : Nat → Nat}
    (free : Free s 90) (fixedMask : mask (fun k => s (2*k)) 0 45 = fixed)
    (rows : List Row) (wide : ∀ j, j < 22 → full.testBit j = true)
    {family exceptional : Nat → Prop} (base : family full)
    (closed : ∀ i, i < 23 → ∀ m, family m → family (m &&& neighbors fixed rows i))
    (soundL : SoundCaps 23 capL) (soundR : SoundCaps 22 capR)
    (checked : ∀ m, family m → capL (leftMask 23 22 (neighbors fixed rows) m) + capR m ≤ b ∨ exceptional m)
    (extra : ∀ m, exceptional m →
      Contained 23 (leftMask 23 22 (neighbors fixed rows) m) (fun i => s (2*(2*i)+1)) →
      Contained 22 m (fun j => s (2*(2*j+1)+1)) → count (fun j => s (2*j+1)) 0 45 ≤ b) :
    count s 0 90 ≤ count (fun i => s (2*i)) 0 45 + b := by
  let odd (i : Nat) := s (2*i+1)
  have oddFree : Free odd 45 := parity_cut free (fun j hj => by omega)
  have fl : Free (fun j => odd (2*j+0)) 23 := parity_cut oddFree (fun j hj => by omega)
  have fr : Free (fun j => odd (2*j+1)) 22 := parity_cut oddFree (fun j hj => by omega)
  have eq := UniquePacking.count_45 odd
  have shortcut (m : Nat) (hm : exceptional m)
      (hl : Contained 23 (leftMask 23 22 (neighbors fixed rows) m) (fun i => odd (2*i)))
      (hr : Contained 22 m (fun i => odd (2*i+1))) :
      count (fun i => odd (2*i)) 0 23 + count (fun i => odd (2*i+1)) 0 22 ≤ b := by
    rw [← eq]; exact extra m hm hl hr
  have upper := upper_with_exceptions fl fr
    (fun i _ j hj left right => selected_pair_compatible free fixedMask rows i j hj left right)
    wide base closed soundL soundR checked shortcut
  have split := count_split s 0 45
  change count s 0 90 = count (fun i => s (2*i)) 0 45 + count odd 0 45 at split
  rw [split, eq]
  exact Nat.add_le_add_left upper _

#print axioms original_upper

end Erdos142Interval90.BicliqueOriginal
