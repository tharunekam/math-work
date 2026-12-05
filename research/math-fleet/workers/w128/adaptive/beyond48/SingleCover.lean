import PartitionBound

namespace FourTermInterval.DensitySweep

/-- One concrete affine cover can certify a whole suffix immediately.
The availability list is fixed before the rank is evaluated. -/
theorem bySingleCover (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (prior : List Nat) (known : ∀ i∈prior,s i = true)
    (avail : List Nat) (same : (List.range' 45 45).filter (allowed prior) = avail)
    (chunks : List Chunk) (valid : validCover chunks = true) (b : Nat)
    (upper : coverBound avail chunks ≤ b) : count s 45 45 ≤ b := by
  have inside : ∀ i∈List.range' 45 45, 45≤i ∧ i<90 :=
    fun i hi => List.mem_range'_1.mp hi
  have cnt := count_survives s (allowed prior) (List.range' 45 45)
    (fun i hi hs => allowed_of_free free (inside i hi).2 hs known)
  rw [same,count_range] at cnt
  have clean : (List.range' 45 45).Nodup := List.nodup_range' 1
  have nd : avail.Nodup := same ▸ List.filter_sublist.nodup clean
  have members : ∀ i ∈ avail, 45≤i ∧ i<90 :=
    fun i hi => inside i (List.mem_filter.mp (same.symm ▸ hi)).1
  exact cnt ▸ Nat.le_trans (coverBound_sound table free avail nd members chunks valid) upper

#print axioms bySingleCover
end FourTermInterval.DensitySweep
