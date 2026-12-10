import Init

namespace BinaryCofactorDensity

/-- Bound the number of distinct covered integers in `[1,N]` by the sum
of the numbers of positive multiples of each covering divisor. -/
theorem count_le_floor_sum (N : Nat) (xs divisors : List Nat)
    (distinct : xs.Nodup)
    (bounds : ∀ x ∈ xs, 0 < x ∧ x ≤ N)
    (cover : ∀ x ∈ xs, ∃ p ∈ divisors, 0 < p ∧ p ∣ x) :
    xs.length ≤ (divisors.map (fun p => N / p)).sum := by
  let multiples := fun p => (List.range (N / p)).map (fun j => (j + 1) * p)
  have subset : xs ⊆ divisors.flatMap multiples := by
    intro x hx
    obtain ⟨hxpos, hxle⟩ := bounds x hx
    obtain ⟨p, hp, hpos, hdiv⟩ := cover x hx
    have lower := Nat.div_pos (Nat.le_of_dvd hxpos hdiv) hpos
    have upper : x / p ≤ N / p := Nat.div_le_div_right hxle
    refine List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨x / p - 1, ?_, ?_⟩⟩
    · exact List.mem_range.mpr (by omega)
    · rw [Nat.sub_add_cancel lower, Nat.div_mul_cancel hdiv]
  simpa [multiples] using distinct.length_le_of_subset subset

/-- The two residue classes in the exponent sieve each contribute `phi`
distinct integers in one interval of length `8*M`. -/
theorem two_classes_le_floor_sum {M phi : Nat} {xs primes : List Nat}
    (distinct : xs.Nodup) (size : xs.length = 2 * phi)
    (bounds : ∀ x ∈ xs, 0 < x ∧ x ≤ 8 * M)
    (cover : ∀ x ∈ xs, ∃ p ∈ primes, 0 < p ∧ p ∣ x) :
    2 * phi ≤ (primes.map (fun p => (8 * M) / p)).sum := by
  simpa only [size] using count_le_floor_sum (8 * M) xs primes distinct bounds cover

#print axioms count_le_floor_sum
#print axioms two_classes_le_floor_sum

end BinaryCofactorDensity
