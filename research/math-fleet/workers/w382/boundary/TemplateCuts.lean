import CrossingTree
import CrossingSplit

namespace Erdos142Interval90.Boundary.TemplateCuts
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.Boundary.ProjectedBound
open Erdos142Interval90.MaskedTemplate Erdos142Interval90.Boundary.CrossingTree

/-- The right half of any supported selection can be bounded by a certified
template containing its first twenty-two available positions. -/
theorem projected_leaf {left available k a : Nat} (upper : Upper a k)
    (contained : available % 2^22 &&& a = available % 2^22) : Bounded left available k := by
  have restricted := CrossingSplit.upper_of_subset upper contained
  intro s free _ supported
  let u := fun i => s (45+i)
  have localFree : Free u 45 := free_translate free (by decide : 45+45≤90)
  have right : count u 0 45 ≤ k := by
    apply restricted u localFree
    intro i early on
    have bit := supported i (by omega) on
    simp [Nat.testBit_mod_two_pow,early,bit]
  simpa only [u,count_translate,Nat.add_zero] using right

theorem exact_case {s : Nat → Bool} {left k : Nat} (free : Free s 90)
    (origin : mask s 0 45 = left) (geometry : Bounded left (ExactPrefix.availability left) k)
    (density : count left.testBit 0 45 + k ≤ 40) : count s 0 90 ≤ 40 := by
  have counts : count s 0 45 = count (mask s 0 45).testBit 0 45 := by
    apply FourTermInterval.GroupedMask.count_agree
    intro i _ within
    simpa only [Nat.zero_add] using (mask_testBit s 0 45 i (by omega)).symm
  rw [origin] at counts
  have upper := CrossingTree.original free origin geometry
  omega

end Erdos142Interval90.Boundary.TemplateCuts
