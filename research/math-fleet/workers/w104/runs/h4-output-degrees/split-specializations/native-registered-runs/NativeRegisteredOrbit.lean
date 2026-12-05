module
public import NativeSigned
public import MersenneInverseOrbitCore

@[expose] public section
namespace MathFleet.W104.Mersenne
open MathFleet.W23.A401119 OMA.S_oeis_a401119

/-- Every accepted run, including every accepted rotated reciprocal, contributes
the very same element of the registered finite set of Frobenius orbits. -/
theorem canonical_orbit_of_registered_run {n k d j : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) (hj : j < n)
    (hrot : d = (2 ^ j * (2 ^ k - 1)) % (2 ^ n - 1) ∨
      (d * (2 ^ k - 1)) % (2 ^ n - 1) = 2 ^ j)
    (hreg : d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4)) :
    orbit n d = orbit n (2 ^ n - 2) := by
  classical
  have hd := (Finset.mem_filter.mp hreg).1
  have last := (canonical_registered_runs_iff hn he hk hkn hd hj hrot).mp hreg
  have hfour : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have upper := (Finset.mem_Icc.mp hd).2
  obtain ⟨i, hi⟩ := inverse_shift_of_last_run hn last (by omega : d < 2^n-1) hrot
  apply orbit_eq_of_mem (by omega : 0 < n)
  exact Finset.mem_image.mpr ⟨i % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
    (power_index_remainder n (2^n-2) i).symm.trans hi.symm⟩

#print axioms canonical_orbit_of_registered_run
end MathFleet.W104.Mersenne
