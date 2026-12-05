module

public import TwoComponentMass

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass
open ProfiniteDomain.ArithmeticCoefficientFibers Filter Topology

/-- Splitting closed points between D(a) and V(a) gives the two entire
Dirichlet series, with their original residue cardinalities. -/
theorem principal_boundary_partition (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) (d : ℕ) (t : ℝ)
    (hclosed : Summable (pointWeight (A ⧸ Ideal.span {a}) d t))
    (hopen : Summable (pointWeight (Localization.Away a) d t)) :
    Summable (pointWeight A d t) ∧
      normalizedMass A d t = normalizedMass (A ⧸ Ideal.span {a}) d t +
        normalizedMass (Localization.Away a) d t := by
  classical
  let I := Ideal.span {a}
  let p := fun m : MaximalSpectrum A => a ∈ m.asIdeal
  let q := quotientClosedPointsEquiv A I
  let l : MaximalSpectrum (A ⧸ I) ≃ {m : MaximalSpectrum A // p m} :=
    q.trans (Equiv.subtypeEquivRight (fun m => Ideal.span_singleton_le_iff_mem m.asIdeal))
  let u := closedPointsLocalizedEquiv A a
  let e := (l.sumCongr u).trans (Equiv.sumCompl p)
  let w := pointWeight A d t
  have hL (x : MaximalSpectrum (A ⧸ I)) : w (e (Sum.inl x)) = pointWeight (A ⧸ I) d t x := by
    change (Nat.card (A ⧸ (q x).1.asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (quotientPointResidue A I x).toEquiv]
    rfl
  have hR (x : MaximalSpectrum (Localization.Away a)) :
      w (e (Sum.inr x)) = pointWeight (Localization.Away a) d t x := by
    change (Nat.card (A ⧸ (u x).1.asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (localizedResidueEquiv A a x).toEquiv]
    rfl
  have hsl : Summable ((w ∘ e) ∘ Sum.inl) := hclosed.congr fun x => (hL x).symm
  have hsr : Summable ((w ∘ e) ∘ Sum.inr) := hopen.congr fun x => (hR x).symm
  refine ⟨e.summable_iff.mp (Summable.sum _ hsl hsr), ?_⟩
  change tsum w / _ = tsum (pointWeight _ d t) / _ + tsum (pointWeight _ d t) / _
  rw [← add_div]
  congr 1
  calc
    _ = tsum (w ∘ e) := (e.tsum_eq w).symm
    _ = _ := (Summable.tsum_sum (f := w ∘ e) hsl hsr).trans (congrArg₂ (· + ·) (tsum_congr hL) (tsum_congr hR))

/-- An order-one dense open and a summable boundary of order zero give
order one for the original ring. Ambient summability follows from the two pieces. -/
theorem mass_one_of_negligible_boundary (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) (d : ℕ)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (A ⧸ Ideal.span {a}) d t))
    (hz : Tendsto (normalizedMass (A ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ho : Tendsto (normalizedMass (Localization.Away a) d) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := hz.add ho
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hs, eventually_summable_of_positive_mass _ d zero_lt_one ho] with t hclosed hopen
  exact (principal_boundary_partition A a d t hclosed hopen).2.symm

end ProfiniteDomain.TwoComponentMass
