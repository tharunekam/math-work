import Fibre21

namespace Erdos142Interval90.Fibre21
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue

/-- An obstruction on a subset of the left sites applies to every board containing them. -/
theorem right_le_of_support {s : Nat → Bool} (free : Free s 90)
    {anchor : Nat} (bounded : anchor < 2^45)
    (contains : ∀ i, anchor.testBit i = true → s i = true)
    {weight : Nat → Nat → Nat → Nat} (valid : ValidScore 90 weight)
    (rows : Nat → List (ForwardCapped.Rule 90))
    (checked : continuation weight rows anchor = true) : count s 45 45 ≤ 19 := by
  apply Nat.le_of_not_lt
  intro many
  obtain ⟨t, number, sub⟩ := thin s 45 45 20 (by omega)
  let u := fun i => if i < 45 then anchor.testBit i else t i
  have retained {i : Nat} (on : u i = true) : s i = true := by
    by_cases h : i < 45
    · exact contains i (by simpa only [u, if_pos h] using on)
    · exact sub i (by simpa only [u, if_neg h] using on)
  have legal : Free u 90 := by
    intro a d pos room x y z v
    exact free a d pos room (retained x) (retained y) (retained z) (retained v)
  have beyond {i : Nat} (h : 45 ≤ i) : anchor.testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bounded (Nat.pow_le_pow_right Nat.zero_lt_two h))
  have same : mask u 0 45 = anchor := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < 45
    · rw [mask_testBit _ 0 45 i h]
      simp only [Nat.zero_add, u, if_pos h]
    · have upper := Erdos142Interval90.TruthColumns.mask_bounded u 0 45
      have power := Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le upper power), beyond (by omega)]
  have tail : count u 45 45 = 20 := by
    rw [←number]
    apply count_agree
    intro i lo _
    simp only [u, if_neg (by omega : ¬i < 45)]
  have past (i : Nat) (on : anchor.testBit i = true) : u i = true := by
    by_cases h : i < 45
    · simpa only [u, if_pos h] using on
    · exact False.elim (Bool.noConfusion (on.symm.trans (beyond (by omega))))
  have empty (i : Nat) (hit : (initialBans anchor).testBit i = true) : u i = false := by
    apply initial_absent legal i
    rwa [same]
  have impossible := AvailabilityCatalogue.complete rows legal (valid u legal)
    45 45 anchor (initialBans anchor) 0 20 (by decide) past empty tail.symm checked
  exact Bool.noConfusion impossible

theorem upper_of_support {s : Nat → Bool} (free : Free s 90)
    (size : count s 0 45 = 21) {anchor : Nat} (bounded : anchor < 2^45)
    (contains : ∀ i, anchor.testBit i = true → s i = true)
    {weight : Nat → Nat → Nat → Nat} (valid : ValidScore 90 weight)
    (rows : Nat → List (ForwardCapped.Rule 90))
    (checked : continuation weight rows anchor = true) : count s 0 90 ≤ 40 := by
  have right := right_le_of_support free bounded contains valid rows checked
  have total := count_append s 0 45 45
  omega

end Erdos142Interval90.Fibre21
