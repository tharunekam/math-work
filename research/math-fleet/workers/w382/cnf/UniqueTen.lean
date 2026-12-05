import CatalogueSample
import CatalogueCounts

namespace Erdos142Interval90.CatalogueSample
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF

/-- The eight-point mask 951 is the only dense progression-free mask on ten positions. -/
theorem unique_ten {s : Nat → Bool} (free : Free s 10) (dense : 8 ≤ count s 0 10) :
    count s 0 10 = 8 ∧ mask s 0 10 = 951 := by
  have upper : count s 0 10 ≤ 8 := upper_of_search (by decide +kernel) free
  have size : count s 0 10 = 8 := by omega
  obtain ⟨m,member,included⟩ := complete free dense
  have eq : m = 951 := by simpa [supports] using member
  subst m
  have population : count (951 : Nat).testBit 0 10 = 8 := by decide +kernel
  have value : mask (951 : Nat).testBit 0 10 = 951 := by decide +kernel
  exact ⟨size,(equal_mask_of_contains included (population.trans size.symm)).trans value⟩

theorem realizes_ten : ∃ s : Nat → Bool, Free s 10 ∧ count s 0 10 = 8 ∧ mask s 0 10 = 951 := by
  refine ⟨(951 : Nat).testBit, ?_, by decide +kernel, by decide +kernel⟩
  have finite : ∀ a d : Fin 10, 0 < d.val → a.val+3*d.val < 10 →
      ¬ ((951 : Nat).testBit a.val = true ∧ (951 : Nat).testBit (a.val+d.val) = true ∧
        (951 : Nat).testBit (a.val+2*d.val) = true ∧ (951 : Nat).testBit (a.val+3*d.val) = true) := by
    decide +kernel
  intro a d hd hi h0 h1 h2 h3
  exact finite ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi ⟨h0,h1,h2,h3⟩

#print axioms unique_ten
#print axioms realizes_ten
end Erdos142Interval90.CatalogueSample
