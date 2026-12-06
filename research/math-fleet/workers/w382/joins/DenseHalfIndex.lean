import WindowBound90
import ForwardCatalogue
import Orientation

namespace Erdos142Interval90.DenseHalves
open FourTermInterval FourTermInterval.Extrema FourTermInterval.ForwardCatalogue

/-- A logarithmic lookup can carry the 90-site bound proved for its accepted leaves. -/
structure CertifiedIndex where
  accepts : Nat → Bool
  upper : ∀ s : Nat → Bool, Free s 90 → accepts (mask s 0 45) = true → count s 0 90 ≤ 40

def CertifiedIndex.leaf (tree : MaskSet)
    (bound : ∀ s : Nat → Bool, Free s 90 → mask s 0 45 ∈ tree.words → count s 0 90 ≤ 40) :
    CertifiedIndex where
  accepts w := tree.contains w
  upper s free hit := bound s free (tree.contains_mem _ hit)

/-- Each comparison chooses an already proved child. Correct routing on a
concrete catalogue is checked separately by ordinary reduction. -/
def CertifiedIndex.fork (cut : Nat) (left right : CertifiedIndex) : CertifiedIndex where
  accepts w := if w < cut then left.accepts w else right.accepts w
  upper := by
    intro s free hit
    by_cases below : mask s 0 45 < cut
    · exact left.upper s free (by simpa only [if_pos below] using hit)
    · exact right.upper s free (by simpa only [if_neg below] using hit)

theorem dense_of_index {words : List Nat} (index : CertifiedIndex)
    (admitted : words.all index.accepts = true)
    (complete : ∀ s : Nat → Bool, Free s 45 → count s 0 45 = 22 → mask s 0 45 ∈ words) :
    ∀ s : Nat → Bool, Free s 90 → count s 0 45 = 22 → count s 0 90 ≤ 40 := by
  intro s free density
  have localFree : Free s 45 := by
    intro a d pos room h0 h1 h2 h3
    exact free a d pos (by omega) h0 h1 h2 h3
  exact index.upper s free (List.all_eq_true.mp admitted _ (complete s localFree density))

/-- The 22-point case suffices for a global bound of 42 once both dense halves
are known to have size at most 22. The latter hypotheses hold by exact_density. -/
theorem upper42_of_dense22
    (limits : ∀ s : Nat → Bool, Free s 90 → 41 ≤ count s 0 90 →
      count s 0 45 ≤ 22 ∧ count s 45 45 ≤ 22)
    (bound : ∀ s : Nat → Bool, Free s 90 → count s 0 45 = 22 → count s 0 90 ≤ 40)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 42 := by
  apply Nat.le_of_not_lt
  intro large
  have both := limits s free (by omega)
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  by_cases left : count s 0 45 = 22
  · have small := bound s free left
    omega
  · have right : count s 45 45 = 22 := by omega
    have first : count (Orientation.reflect 90 s) 0 45 = count s 45 45 :=
      Orientation.count_reflect s 90 0 45 (by decide)
    have same : count (Orientation.reflect 90 s) 0 90 = count s 0 90 :=
      Orientation.count_reflect s 90 0 90 (by decide)
    have small := bound _ (Orientation.free_reflect free) (first.trans right)
    omega

end Erdos142Interval90.DenseHalves
