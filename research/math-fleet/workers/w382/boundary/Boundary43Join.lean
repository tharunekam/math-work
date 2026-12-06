import BoundaryAll22
import Pop22Complete
import RemainingCases

namespace Erdos142Interval90.Boundary
open FourTermInterval FourTermInterval.Extrema

theorem front_is_free {s : Nat → Bool} (free : Free s 90) : Free s 45 := by
  intro a d pos inside h0 h1 h2 h3
  exact free a d pos (by omega) h0 h1 h2 h3

/-- Connect the separately checked catalogue partitions by their actual entries. -/
theorem no_pair_of_complete_census
    (aligned : ∀ w ∈ FourTermInterval.Population22Partition.Pop22Complete.words,
      w ∈ Exact22.words)
    {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 22) (right : count s 45 45 = 22) : False := by
  have reflected : count (reversed s) 0 45 = 22 := by
    have eq := CertifiedContiguous.backwards_count s 0 45 (by decide)
    change count (reversed s) 0 45 = count s 45 45 at eq
    exact eq.trans right
  have member (t : Nat → Bool) (ok : Free t 90) (size : count t 0 45 = 22) :
      mask t 0 45 ∈ Exact22.words := by
    apply aligned
    apply (FourTermInterval.Population22Partition.Pop22Complete.exact_membership _).mpr
    exact ⟨t, front_is_free ok, size, rfl⟩
  exact Exact22.no_matching_ends free (member s free left) (member _ (reversed_free free) reflected)

/-- Once the complete census and boundary matrix have been matched, 44 is impossible. -/
theorem upper43_of_aligned
    (aligned : ∀ w ∈ FourTermInterval.Population22Partition.Pop22Complete.words,
      w ∈ Exact22.words)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 43 := by
  apply Nat.le_of_not_lt
  intro dense
  obtain ⟨left, right⟩ := (CertifiedContiguous.exact_density free).1 (by omega)
  have split : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  exact no_pair_of_complete_census aligned free (by omega) (by omega)

end Erdos142Interval90.Boundary
