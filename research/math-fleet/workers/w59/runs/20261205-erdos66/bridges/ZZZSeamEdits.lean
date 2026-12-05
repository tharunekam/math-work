import BoundedDeletions
import ZZWitness4377
import ZZWitness4382

/-! Four original points must be removed to repair either of two concrete witnesses. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates

theorem h4377_requires_four_deletions (A : Set ℕ) (hA : dyadicRow 4377 (sumRep A 4377)) :
    4 ≤ (Witness4377.support.filter fun x => x ∉ A).card := by
  apply forced_deletions Witness4377.support A 4377 32 4
  · rw [Witness4377.next_count]
  · exact hA.2.trans_eq (by decide +kernel)

theorem h4382_requires_four_deletions (A : Set ℕ) (hA : dyadicRow 4382 (sumRep A 4382)) :
    4 ≤ (Witness4382.support.filter fun x => x ∉ A).card := by
  apply forced_deletions Witness4382.support A 4382 32 4
  · rw [Witness4382.next_count]
  · exact hA.2.trans_eq (by decide +kernel)

end Erdos66Certificates

#print axioms Erdos66Certificates.h4377_requires_four_deletions
#print axioms Erdos66Certificates.h4382_requires_four_deletions
