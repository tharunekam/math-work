import CompositeWindowSuite

namespace W9061570.CompositeWindows

/-- In every commutative ring, the same variable factor cannot give
two distinct coefficients the common value -1. -/
theorem common_same_slope {R : Type*} [CommRing R] {c d x : R}
    (hc : c * x + 1 = 0) (hd : d * x + 1 = 0) : c = d := by
  have hc' : c * x = -1 := by linear_combination hc
  have hd' : d * x = -1 := by linear_combination hd
  have h : c * (d * x) = d * (c * x) := by ring
  rw [hc', hd'] at h
  simpa using h

/-- For one odd and one even slope the obstruction is a sum, which is
strictly positive for the actual positive decimal coefficients. -/
theorem common_mixed_slope {R : Type*} [CommRing R] {c d x : R} {u v : ℕ}
    (hu : Odd u) (hv : Even v) (hc : c * x ^ u + 1 = 0)
    (hd : d * x ^ v + 1 = 0) : d ^ u + c ^ v = 0 := by
  have hc' : c * x ^ u = -1 := by linear_combination hc
  have hd' : d * x ^ v = -1 := by linear_combination hd
  have h : d ^ u * (c * x ^ u) ^ v = c ^ v * (d * x ^ v) ^ u := by
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm u v]
    ring
  rw [hc', hd', hv.neg_one_pow, hu.neg_one_pow] at h
  linear_combination h

/-- A common prime for two distinct sites has a fixed upper bound independent
of the translate. Each chosen prime can therefore be made private to its
site across every member of one common arithmetic progression. -/
theorem private_suite {ι : Type*} [DecidableEq ι] (f : ι → ℕ → ℕ)
    (avail : ∀ i, FreshOnProgressions (f i)) (bound : ι → ι → ℕ)
    (hcollision : ∀ i j n p, i ≠ j → p.Prime → p ∣ f i n → p ∣ f j n →
      p ≤ bound i j)
    (sites : List ι) (start step : ℕ) (hs : 0 < start) (ht : 0 < step)
    (avoid : Finset ℕ) :
    ∃ a b : ℕ, ∃ pairs : List (ι × ℕ), 0 < b ∧ pairs.map Prod.fst = sites ∧
      (pairs.map Prod.snd).Nodup ∧ ∀ e ∈ pairs, e.2.Prime ∧ e.2 ∉ avoid ∧
        ∀ k, e.2 ∣ f e.1 (start + step * (a + b * k)) ∧
          ∀ j ∈ sites, j ≠ e.1 → ¬ e.2 ∣ f j (start + step * (a + b * k)) := by
  classical
  let bad := sites.toFinset.biUnion (fun i =>
    sites.toFinset.biUnion (fun j => Finset.range (bound i j + 1)))
  obtain ⟨a, b, ps, hb, hitems, hn, hps⟩ :=
    finite_suite f avail sites start step hs ht (avoid ∪ bad)
  refine ⟨a, b, ps, hb, hitems, hn, ?_⟩
  intro e he
  obtain ⟨hp, hout, hdiv⟩ := hps e he
  refine ⟨hp, fun h => hout (Finset.mem_union.mpr (Or.inl h)), ?_⟩
  intro k
  refine ⟨hdiv k, ?_⟩
  intro j hj hne hc
  have hbd := hcollision e.1 j _ e.2 (Ne.symm hne) hp (hdiv k) hc
  have hi : e.1 ∈ sites := by
    rw [← hitems]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  apply hout
  apply Finset.mem_union.mpr
  right
  exact Finset.mem_biUnion.mpr ⟨e.1, List.mem_toFinset.mpr hi,
    Finset.mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr hj,
      Finset.mem_range.mpr (by omega)⟩⟩

end W9061570.CompositeWindows
