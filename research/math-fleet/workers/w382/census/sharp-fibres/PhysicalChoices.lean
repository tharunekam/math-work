import CentralFibre
import PackedFreeComplete

namespace Erdos142Interval90.PhysicalChoices
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre

def pair (left right : Nat) : Nat := left ||| (right <<< 45)

def compatible (left right : Nat) : Bool :=
  if pair left right < 2^90 then PackedFree.check 90 (pair left right) else true

theorem compatible_of_present {s : Nat → Bool} {left right : Nat}
    (free : Free s 90) (small : left < 2^45) (front : Contains s 45 left)
    (back : RightContains s right) : compatible left right = true := by
  have subset (i : Nat) (inside : i < 90) (hit : (pair left right).testBit i = true) :
      s i = true := by
    rw [pair, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with first | second
    · have early : i < 45 := by
        by_cases late : 45 ≤ i
        · have off := Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two late))
          exact False.elim (Bool.noConfusion (off.symm.trans first))
        · omega
      exact front i early first
    · by_cases late : 45 ≤ i
      · have active : right.testBit (i-45) = true := by
          simpa only [Nat.testBit_shiftLeft, late, decide_true, Bool.true_and] using second
        have selected := back (i-45) (by omega) active
        change s (45 + (i-45)) = true at selected
        simpa only [show 45 + (i-45) = i by omega] using selected
      · simp [Nat.testBit_shiftLeft, late] at second
  unfold compatible
  split
  · apply PackedFree.check_of_free (by assumption)
    intro a d pos inside h₀ h₁ h₂ h₃
    exact free a d pos inside (subset a (by omega) h₀) (subset (a+d) (by omega) h₁)
      (subset (a+2*d) (by omega) h₂) (subset (a+3*d) inside h₃)
  · rfl

theorem add_right {s : Nat → Bool} {core j : Nat} (back : RightContains s core)
    (chosen : s (45+j) = true) : RightContains s (core ||| 2^j) := by
  intro k inside hit
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hit
  rcases hit with inherited | equal
  · exact back k inside inherited
  · subst k
    exact chosen

def allowedCheck (left core possible : Nat) : Bool :=
  (List.range 45).all (fun j => possible.testBit j || !compatible left (core ||| 2^j))

def patterns (required permitted : Nat → Bool) : Nat → Nat → List Nat
  | _, 0 => [0]
  | start, width+1 =>
    let tail := patterns required permitted (start+1) width
    let selected := tail.map (fun word => 1 + 2*word)
    let omitted := tail.map (fun word => 2*word)
    if required start then selected
    else if permitted start then omitted ++ selected else omitted

theorem patterns_cover (s required permitted : Nat → Bool) (start width : Nat)
    (must : ∀ j, start ≤ j → j < start+width → required j = true → s j = true)
    (may : ∀ j, start ≤ j → j < start+width → s j = true → permitted j = true) :
    mask s start width ∈ patterns required permitted start width := by
  induction width generalizing start with
  | zero => simp [mask, patterns]
  | succ n ih =>
    have tail := ih (start+1)
      (fun j lo hi => must j (by omega) (by omega))
      (fun j lo hi => may j (by omega) (by omega))
    cases chosen : s start with
    | true =>
      have can := may start (Nat.le_refl _) (by omega) chosen
      have present : 1+2*mask s (start+1) n ∈
          (patterns required permitted (start+1) n).map (fun w => 1+2*w) :=
        List.mem_map.mpr ⟨_,tail,rfl⟩
      by_cases requiredHere : required start = true
      · simpa [patterns, mask, chosen, requiredHere] using present
      · simpa [patterns, mask, chosen, requiredHere, can] using
          (List.mem_append_right
            ((patterns required permitted (start+1) n).map (fun w => 2*w)) present)
    | false =>
      have unnecessary : required start = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact Bool.noConfusion (chosen.symm.trans (must start (Nat.le_refl _) (by omega) h))
      have absent : 2*mask s (start+1) n ∈
          (patterns required permitted (start+1) n).map (fun w => 2*w) :=
        List.mem_map.mpr ⟨_,tail,rfl⟩
      by_cases possible : permitted start = true
      · simpa [patterns, mask, chosen, unnecessary, possible] using
          (List.mem_append_left
            ((patterns required permitted (start+1) n).map (fun w => 1+2*w)) absent)
      · simpa [patterns, mask, chosen, unnecessary, possible] using absent

private theorem translate_mask (s : Nat → Bool) (a i n : Nat) :
    mask (fun j => s (a+j)) i n = mask s (a+i) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [mask, ih, Nat.add_assoc]

def choices (left core possible : Nat) : List Nat :=
  (patterns core.testBit possible.testBit 0 45).filter (compatible left)

theorem choices_cover {s : Nat → Bool} {left core possible : Nat}
    (free : Free s 90) (small : left < 2^45) (front : Contains s 45 left)
    (back : RightContains s core) (allowed : allowedCheck left core possible = true) :
    mask s 45 45 ∈ choices left core possible := by
  let selector := fun j => s (45+j)
  have may (j : Nat) (inside : j < 45) (selected : selector j = true) :
      possible.testBit j = true := by
    have tested := List.all_eq_true.mp allowed j (List.mem_range.mpr inside)
    have live := compatible_of_present free small front (add_right back selected)
    simpa only [live, Bool.not_true, Bool.or_false] using tested
  have pat := patterns_cover selector core.testBit possible.testBit 0 45
    (fun j _ hi => back j (by omega))
    (fun j _ hi => may j (by omega))
  have translated : mask selector 0 45 = mask s 45 45 := by
    simpa only [selector, Nat.add_zero] using translate_mask s 45 0 45
  rw [translated] at pat
  have actual : RightContains s (mask s 45 45) := by
    intro j inside value
    simpa only [mask_testBit s 45 45 j inside] using value
  exact List.mem_filter.mpr ⟨pat, compatible_of_present free small front actual⟩

#print axioms compatible_of_present
#print axioms patterns_cover
#print axioms choices_cover
end Erdos142Interval90.PhysicalChoices
