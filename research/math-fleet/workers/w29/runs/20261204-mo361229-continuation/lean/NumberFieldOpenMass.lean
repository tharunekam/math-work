module

public import NumberFieldClosedPointMass
public import LocalizedClosedPoints

@[expose] public section

namespace ProfiniteDomain.NumberFieldClosedPointMass

open NumberField Filter Topology

/-- In a Noetherian ring of dimension at most one in which nonzero primes are
maximal, the vanishing set of a nonzero element has finitely many closed points.
This applies to arbitrary orders, including nonmaximal ones. -/
theorem finite_closed_points_of_dimension_one (A : Type) [CommRing A] [IsNoetherianRing A]
    [Ring.DimensionLEOne A] (a : A) (ha : a ≠ 0) :
    {m : MaximalSpectrum A | a ∈ m.asIdeal}.Finite := by
  let I : Ideal A := Ideal.span {a}
  have hI : I ≠ ⊥ := by
    intro hzero
    have hx : a ∈ I := Ideal.subset_span (by simp)
    rw [hzero] at hx
    exact ha (Ideal.mem_bot.mp hx)
  let f := fun m : MaximalSpectrum A => m.asIdeal
  have hi : Function.Injective f := fun _ _ h => MaximalSpectrum.ext h
  have hfin : (f ⁻¹' I.minimalPrimes).Finite :=
    Set.Finite.preimage hi.injOn (Ideal.finite_minimalPrimes_of_isNoetherianRing A I)
  apply hfin.subset
  intro m hm
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le
    (show I ≤ m.asIdeal from (Ideal.span_singleton_le_iff_mem _).mpr hm)
  have hn : P ≠ ⊥ := fun hz => hI (le_bot_iff.mp (hz ▸ hP.le))
  have he := (hP.isPrime.isMaximal hn).eq_of_le m.isMaximal.ne_top hPm
  change m.asIdeal ∈ I.minimalPrimes
  exact he ▸ hP

/-- Every principal localization of a number ring has leading closed-point mass
one. Its actual residue cardinalities agree with those away from the finite set
of primes dividing the localizing element. -/
theorem principal_open_mass_order_one (K : Type) [Field K] [NumberField K]
    (a : RingOfIntegers K) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away a),
      (Nat.card ((Localization.Away a) ⧸ m.asIdeal) : ℝ) ^ (-(t + 1))) /
        Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  let O := RingOfIntegers K
  let s := {m : MaximalSpectrum O | a ∈ m.asIdeal}
  let e := Decomposition.closedPointsLocalizedEquiv O a
  have h := maximal_mass_remove_finite K s (finite_closed_points_of_dimension_one O a ha)
  apply h.congr
  intro t
  congr 1
  calc
    _ = ∑' m : MaximalSpectrum (Localization.Away a), residueWeight K t (e m).1 :=
      (e.tsum_eq (fun m => residueWeight K t m.1)).symm
    _ = _ := by
      apply tsum_congr
      intro m
      unfold residueWeight
      rw [Nat.card_congr (Decomposition.localizedResidueEquiv O a m).toEquiv]

end ProfiniteDomain.NumberFieldClosedPointMass
