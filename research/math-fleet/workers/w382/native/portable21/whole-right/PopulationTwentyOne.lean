import MixedFront

namespace Erdos142Interval90.MixedFront
open FourTermInterval FourTermInterval.Extrema
open FourTermInterval.GroupedMask (Oracle count_agree)
open FourTermInterval.PositivePhysical (Reaches)
open Erdos142Interval90.PhysicalDecision (Known)
open Erdos142Interval90.WholeRight (Bank)

private theorem mask_known (s : Nat → Bool) : Known s (mask s 0 45) := by
  intro i present
  by_cases small : i < 45
  · have equal := mask_testBit s 0 45 i small
    rw [Nat.zero_add] at equal
    exact ⟨by omega,equal.symm.trans present⟩
  · have width := TruthColumns.mask_bounded s 0 45
    have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le width
      (Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)))
    exact False.elim (Bool.noConfusion (present.symm.trans off))

private theorem mask_free {s : Nat → Bool} (free : Free s 90) :
    Free (mask s 0 45).testBit 45 := by
  intro a d pos room p0 p1 p2 p3
  have bit (i : Nat) (hi : i < 45) (yes : (mask s 0 45).testBit i = true) : s i = true := by
    have eq := mask_testBit s 0 45 i hi
    rw [Nat.zero_add] at eq
    exact eq.symm.trans yes
  exact free a d pos (by omega) (bit _ (by omega) p0) (bit _ (by omega) p1)
    (bit _ (by omega) p2) (bit _ room p3)

/-- Once the finite left-word computation and physical footprint theorem are checked,
the exact twenty-one case applies to every physical selection on the ninety-site interval. -/
theorem population_twenty_one {cap : Nat → Nat} (oracle : Oracle 23 cap)
    {survivors : List Nat} (bank : Bank survivors)
    (route : ∀ w, w < 2^45 → Free w.testBit 45 → count w.testBit 0 45 = 21 →
      w ∈ survivors ∨ excluded cap w = true)
    (coverage : ∀ s, Free s 90 → 20 ≤ count s 45 45 → ∃ p, Reaches s p)
    (s : Nat → Bool) (free : Free s 90) (population : count s 0 45 = 21) :
    count s 0 90 ≤ 40 := by
  let w := mask s 0 45
  have equal : count w.testBit 0 45 = count s 0 45 := by
    apply count_agree
    intro i _ hi
    simpa only [w,Nat.zero_add] using mask_testBit s 0 45 i (by omega)
  have routing := route w (TruthColumns.mask_bounded s 0 45) (mask_free free) (equal.trans population)
  have right := bank_or_cuts oracle bank routing coverage s free (mask_known s)
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

#print axioms population_twenty_one
end Erdos142Interval90.MixedFront
