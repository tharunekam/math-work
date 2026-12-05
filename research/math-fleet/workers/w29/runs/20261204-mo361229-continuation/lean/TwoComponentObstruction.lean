namespace ProfiniteDomain.FrobeniusCounts

/-- The number of fixed points on one orbit of length r under the nth power. -/
def orbitContribution (r n : ℕ) : ℕ := if r ∣ n then r else 0

/-- At arbitrarily large degrees, two nonempty Frobenius orbits have at least
one more fixed point than a single orbit of any given size. Hence a lower
point bound from two disjoint components already contradicts a one-orbit
source, without estimating the intersections of all target components. -/
theorem two_orbits_exceed_one (r s t N : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ∃ n : ℕ, N ≤ n ∧ orbitContribution r n < orbitContribution s n + orbitContribution t n := by
  by_cases h : r ∣ s
  · let n := (N + 1) * (r * s * t)
    have hprod : 0 < r * s * t := Nat.mul_pos (Nat.mul_pos hr hs) ht
    have hn : N + 1 ≤ n := Nat.le_mul_of_pos_right _ hprod
    have hd : r * s * t ∣ n := dvd_mul_left _ _
    have dr : r ∣ n := (dvd_mul_right r s).trans ((dvd_mul_right (r * s) t).trans hd)
    have ds : s ∣ n := (dvd_mul_left s r).trans ((dvd_mul_right (r * s) t).trans hd)
    have dt : t ∣ n := (dvd_mul_left t (r * s)).trans hd
    refine ⟨n, by omega, ?_⟩
    simp only [orbitContribution, if_pos dr, if_pos ds, if_pos dt]
    have := Nat.le_of_dvd hs h
    omega
  · let k := (N + 1) * (r * s)
    have hk : N + 1 ≤ k := Nat.le_mul_of_pos_right _ (Nat.mul_pos hr hs)
    have hd : r * s ∣ k := dvd_mul_left _ _
    have dr : r ∣ k := (dvd_mul_right r s).trans hd
    have ds : s ∣ k := (dvd_mul_left s r).trans hd
    have dr' : ¬ r ∣ s + k := fun hx => h ((Nat.dvd_add_iff_left dr).mpr hx)
    have ds' : s ∣ s + k := dvd_add (dvd_refl _) ds
    refine ⟨s + k, by omega, ?_⟩
    simp only [orbitContribution, if_neg dr', if_pos ds']
    omega

/-- Uniform errors of less than one third for two disjoint source pieces and
the ambient count are incompatible with a single-orbit leading coefficient. -/
theorem no_two_orbit_point_bounds
    (r s t : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (X Y Z : ℕ → ℝ) (N : ℕ)
    (separate : ∀ n, N ≤ n → Y n + Z n ≤ X n)
    (hx : ∀ n, N ≤ n → |X n - orbitContribution r n| < 1 / 3)
    (hy : ∀ n, N ≤ n → |Y n - orbitContribution s n| < 1 / 3)
    (hz : ∀ n, N ≤ n → |Z n - orbitContribution t n| < 1 / 3) : False := by
  obtain ⟨n, hn, hgap⟩ := two_orbits_exceed_one r s t N hr hs ht
  have gap : (orbitContribution r n : ℝ) + 1 ≤
      (orbitContribution s n : ℝ) + orbitContribution t n := by exact_mod_cast hgap
  have hu := (abs_lt.mp (hx n hn)).2
  have hv := (abs_lt.mp (hy n hn)).1
  have hw := (abs_lt.mp (hz n hn)).1
  linarith [separate n hn]

end ProfiniteDomain.FrobeniusCounts
