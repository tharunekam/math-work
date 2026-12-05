import PackingCheck
import Extrema
import Parity

namespace Erdos142Interval90.UniquePacking

open FourTermInterval FourTermInterval.Extrema FourTermInterval.Packing

/-- The rejected value of each bit has an ordinary packing certificate. -/
inductive Trail where
  | done
  | on (x : Nat) (bad : Certificate) (next : Trail)
  | off (x : Nat) (bad : Certificate) (next : Trail)

def checkTrail (n b width p target : Nat) : Trail → List Nat → List Nat → Bool
  | .done, yes, no => (List.range width).all fun j =>
      if target.testBit j then yes.contains (2*j+p) else no.contains (2*j+p)
  | .on x bad next, yes, no =>
      decide (x < n) && check n b bad yes (x::no) &&
      checkTrail n b width p target next (x::yes) no
  | .off x bad next, yes, no =>
      decide (x < n) && check n b bad (x::yes) no &&
      checkTrail n b width p target next yes (x::no)

theorem trail_sound {s : Nat → Bool} {n b width p target : Nat}
    (free : Free s n) (large : b < count s 0 n) (trail : Trail) (yes no : List Nat)
    (hy : ∀ x ∈ yes, s x = true) (hn : ∀ x ∈ no, x < n ∧ s x = false)
    (checked : checkTrail n b width p target trail yes no = true) :
    ∀ j < width, s (2*j+p) = target.testBit j := by
  induction trail generalizing yes no with
  | done =>
    intro j hj
    simp only [checkTrail] at checked
    have found := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
    cases e : target.testBit j with
    | false =>
      rw [e] at found
      exact (hn _ (List.contains_iff_mem.mp found)).2
    | true =>
      rw [e] at found
      exact hy _ (List.contains_iff_mem.mp found)
  | on x bad next ih =>
    simp only [checkTrail, Bool.and_eq_true, decide_eq_true_eq] at checked
    cases e : s x with
    | true => exact ih (x::yes) no (by simpa [e] using hy) hn checked.2
    | false =>
      have cap := sound free bad yes (x::no) hy
        (by simpa [e, checked.1.1] using hn) checked.1.2
      exact (Nat.not_lt_of_ge cap large).elim
  | off x bad next ih =>
    simp only [checkTrail, Bool.and_eq_true, decide_eq_true_eq] at checked
    cases e : s x with
    | false => exact ih yes (x::no) hy (by simpa [e, checked.1.1] using hn) checked.2
    | true =>
      have cap := sound free bad (x::yes) no (by simpa [e] using hy) hn checked.1.2
      exact (Nat.not_lt_of_ge cap large).elim

def evenList (fixed width : Nat) (value : Bool) : List Nat :=
  ((List.range width).filter (fun j => decide (fixed.testBit j = value))).map (2*·)

theorem even_bit {s : Nat → Bool} {fixed width j : Nat}
    (h : mask (fun i => s (2*i)) 0 width = fixed) (hj : j < width) :
    s (2*j) = fixed.testBit j := by
  have bit := mask_testBit (fun i => s (2*i)) 0 width j hj
  simpa only [h, Nat.zero_add] using bit.symm

theorem even_facts {s : Nat → Bool} {fixed width : Nat}
    (h : mask (fun i => s (2*i)) 0 width = fixed) (value : Bool) :
    ∀ x ∈ evenList fixed width value, x < 2*width-1 ∧ s x = value := by
  intro x member
  obtain ⟨j, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨small, bit⟩ := List.mem_filter.mp inside
  have hj := List.mem_range.mp small
  exact ⟨by omega, (even_bit h hj).trans (of_decide_eq_true bit)⟩

theorem same_totals {f g : Nat → Bool} (i n : Nat)
    (h : ∀ j, i ≤ j → j < i+n → f j = g j) :
    count f i n = count g i n ∧ mask f i n = mask g i n := by
  induction n generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have first := h i (by omega) (by omega)
    obtain ⟨tailCount, tailMask⟩ := ih (i+1) (by
      intro j lo hi
      exact h j (by omega) (by omega))
    exact ⟨by simp only [count, first, tailCount], by simp only [mask, first, tailMask]⟩

set_option maxRecDepth 4096 in
theorem count_45 (s : Nat → Bool) : count s 0 45 =
    count (fun i => s (2*i)) 0 23 + count (fun i => s (2*i+1)) 0 22 := by
  have paired := count_split (fun j => s (j+1)) 0 22
  change count s 1 44 = count (fun i => s (2*i+1)) 0 22 +
    count (fun i => s (2*i)) 1 22 at paired
  change (if s 0 then 1 else 0) + count s 1 44 =
    ((if s 0 then 1 else 0) + count (fun i => s (2*i)) 1 22) +
    count (fun i => s (2*i+1)) 0 22
  omega

end Erdos142Interval90.UniquePacking
