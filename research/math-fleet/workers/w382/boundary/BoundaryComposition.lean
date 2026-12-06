import BoundaryGeometry

namespace Erdos142Interval90.Boundary
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns

/-- Pages give short individual lookups while the packed form checks all
coordinate closures using one integer operation per coordinate. -/
inductive Pages where
  | word (value : Nat)
  | split (cut : Nat) (lo hi : Pages)

def Pages.lookup : Pages → Nat → Bool
  | .word value, i => value.testBit i
  | .split cut lo hi, i => if i < cut then lo.lookup i else hi.lookup (i-cut)

def Pages.packed : Pages → Nat
  | .word value => value
  | .split cut lo hi => append lo.packed hi.packed cut

theorem Pages.lookup_correct (pages : Pages) (i : Nat) :
    pages.lookup i = pages.packed.testBit i := by
  induction pages generalizing i with
  | word => rfl
  | split cut lo hi left right =>
    rw [Pages.packed, append_get]
    by_cases h : i < cut
    · simpa only [Pages.lookup, if_pos h] using left i
    · simpa only [Pages.lookup, if_neg h] using right (i-cut)

def reversed (s : Nat → Bool) (i : Nat) := s (89-i)

theorem reversed_free {s : Nat → Bool} (free : Free s 90) : Free (reversed s) 90 := by
  intro a d positive within p0 p1 p2 p3
  exact free (89-(a+3*d)) d positive (by omega) p3
    (by simpa only [reversed, show 89-(a+3*d)+d = 89-(a+2*d) by omega] using p2)
    (by simpa only [reversed, show 89-(a+3*d)+2*d = 89-(a+d) by omega] using p1)
    (by simpa only [reversed, show 89-(a+3*d)+3*d = 89-a by omega] using p0)

def mirrorEarly (word : Nat) : Nat := mask (fun i => word.testBit (44-i)) 0 22

theorem mirror_site {s : Nat → Bool} (word : Nat) (agrees : ∀ i < 22, word.testBit (44-i) = s (45+i)) :
    mirrorEarly word = mask s 45 22 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 22
  · simpa only [mirrorEarly, mask_testBit _ _ _ _ h, Nat.zero_add] using agrees i h
  · have pow := Nat.pow_le_pow_right Nat.zero_lt_two (show 22 ≤ i by omega)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _) pow)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _) pow)).symm

theorem mirror_front (s : Nat → Bool) :
    mirrorEarly (mask s 0 45) = mask (reversed s) 45 22 := by
  apply mirror_site
  intro i hi
  rw [mask_testBit _ _ _ _ (by omega), Nat.zero_add]
  change s (44-i) = s (89-(45+i))
  congr 1 <;> omega

theorem mirror_back (s : Nat → Bool) :
    mirrorEarly (mask (reversed s) 0 45) = mask s 45 22 := by
  apply mirror_site
  intro i hi
  rw [mask_testBit _ _ _ _ (by omega), Nat.zero_add]
  change s (89-(44-i)) = s (45+i)
  congr 1 <;> omega

theorem disjoint {s : Nat → Bool} (free : Free s 90) :
    mask s 45 22 &&& bans (mask s 0 45) 22 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases inside : i < 22
  · rw [mask_testBit _ _ _ _ inside]
    cases right : s (45+i) with
    | false => rfl
    | true => simp only [Bool.true_and, bans_clear free inside right]
  · have pow := Nat.pow_le_pow_right Nat.zero_lt_two (show 22 ≤ i by omega)
    have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded s 45 22) pow)
    simp only [off, Bool.false_and]

def approved (pages : Pages) (exceptions : List Nat) (w : Nat) : Bool :=
  pages.lookup (mirrorEarly w) && (!pages.lookup (allowed w) || exceptions.contains w)

theorem must_be_exception {s : Nat → Bool} {pages : Pages} {exceptions : List Nat}
    (closed : Closed pages.packed 22) (free : Free s 90)
    (left : approved pages exceptions (mask s 0 45) = true)
    (right : pages.lookup (mask s 45 22) = true) : mask s 0 45 ∈ exceptions := by
  have seed := (pages.lookup_correct _).symm.trans right
  have found := (pages.lookup_correct _).trans (reaches_allowed closed free seed)
  have result := (Bool.and_eq_true_iff.mp left).2
  simpa [found] using result

def collides (a b : Nat) : Bool :=
  decide (mirrorEarly b &&& bans a 22 ≠ 0 ∨ mirrorEarly a &&& bans b 22 ≠ 0)

theorem exclude {s : Nat → Bool} {pages : Pages} {exceptions : List Nat}
    (closed : Closed pages.packed 22) (free : Free s 90)
    (left : approved pages exceptions (mask s 0 45) = true)
    (right : approved pages exceptions (mask (reversed s) 0 45) = true)
    (matrix : exceptions.all (fun a => exceptions.all (collides a)) = true) : False := by
  have seedLeft := (Bool.and_eq_true_iff.mp left).1
  have seedRight := (Bool.and_eq_true_iff.mp right).1
  rw [mirror_front] at seedLeft
  rw [mirror_back] at seedRight
  have a := must_be_exception closed free left seedRight
  have b := must_be_exception closed (reversed_free free) right seedLeft
  have hit := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp matrix _ a) _ b)
  have clearLeft := disjoint free
  have clearRight := disjoint (reversed_free free)
  rcases hit with first | second
  · apply first
    rw [mirror_back]
    exact clearLeft
  · apply second
    rw [mirror_front]
    exact clearRight

end Erdos142Interval90.Boundary
