module

public import BoundaryIntegerOpens
public import NegligibleOpen

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass
open Filter Topology

/-- Raising the real Dirichlet exponent preserves an order-zero estimate
because every finite residue field has at least one element. -/
theorem negligible_of_larger_exponent (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (k D : ℕ) (hk : k ≤ D)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A k t))
    (hz : Tendsto (normalizedMass A k) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A D t)) ∧
      Tendsto (normalizedMass A D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hweight (t : ℝ) (m : MaximalSpectrum A) : pointWeight A D t m ≤ pointWeight A k t m := by
    letI : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
    have hcard : (1 : ℝ) ≤ (Nat.card (A ⧸ m.asIdeal) : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := A ⧸ m.asIdeal)).ne')
    apply Real.rpow_le_rpow_of_exponent_le hcard
    have hcast : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hk
    linarith
  have hsum (t : ℝ) (hst : Summable (pointWeight A k t)) :
      Summable (pointWeight A D t) := Summable.of_nonneg_of_le
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) (hweight t) hst
  refine ⟨hs.mono hsum, ?_⟩
  have hlog : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ Real.log (1 / t) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h0 h1
    exact Real.log_nonneg ((one_le_div (show 0 < t from h0)).mpr h1.le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · filter_upwards [hlog] with t ht
    exact div_nonneg (tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) ht
  · filter_upwards [hlog, hs] with t ht hst
    exact div_le_div_of_nonneg_right ((hsum t hst).tsum_le_tsum (hweight t) hst) ht

/-- The dimension of a principal open is bounded by that of the original
finite-type integer algebra. -/
theorem dimension_principal_open_le (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) : ringKrullDim (Localization.Away a) ≤ ringKrullDim A := by
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro I hI
  let m : MaximalSpectrum (Localization.Away a) := ⟨I, hI⟩
  letI : I.IsPrime := hI.isPrime
  let r := (closedPointsLocalizedEquiv A a m).1
  exact (IsLocalization.AtPrime.ringKrullDim_eq_height I (Stalk m)).symm.le.trans
    ((localizedClosedDimension A a m).le.trans
      ((IsLocalization.AtPrime.ringKrullDim_eq_height r.asIdeal (Stalk r)).le.trans
        (Ideal.height_le_ringKrullDim_of_ne_top r.isMaximal.ne_top)))

/-- Every finite-type arithmetic ring of dimension strictly below D has a
single nonzero integer after whose inversion its order-D point mass is zero.
All further integer restrictions work as well. -/
theorem exists_negligible_integer_open_of_dimension_gap (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] (D : ℕ) (gap : ringKrullDim A + 1 ≤ (D : WithBot ℕ∞)) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ m : ℤ, n ∣ m →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Localization.Away (m : A)) D t)) ∧
      Tendsto (normalizedMass (Localization.Away (m : A)) D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply exists_zero_mass_integer_open_of_component_opens A D
  intro P
  let B := A ⧸ P.1
  letI : P.1.IsPrime := P.property.1.1
  letI ftB : Algebra.FiniteType ℤ B :=
    quotient_int_finiteType A P.1 _
  letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := canonical_int_finiteType B _ ftB
  rcases CharP.exists' B with hzero | ⟨p, hprime, hchar⟩
  · letI : CharZero B := hzero
    obtain ⟨z, hz, k, hdim, hs, hm⟩ := ArithmeticGlobalMass.exists_integer_open_negligible_mass B
    let T := Localization.Away (z : B)
    letI ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
    letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra T) := canonical_int_finiteType T _ ftT
    have hbound : ringKrullDim T ≤ ringKrullDim A :=
      (dimension_principal_open_le B (z : B)).trans (ringKrullDim_quotient_le P.1)
    have hdimle : ((k + 1 : ℕ) : WithBot ℕ∞) + 1 ≤ (D : WithBot ℕ∞) := by
      rw [← hdim]
      exact (add_le_add hbound le_rfl).trans gap
    have hk : k + 2 ≤ D := by exact_mod_cast hdimle
    have hw (t : ℝ) : ArithmeticGlobalMass.pointWeight T k (1 + t) = pointWeight T (k + 2) t := by
      funext m
      unfold ArithmeticGlobalMass.pointWeight pointWeight
      push_cast
      congr 1
      ring
    refine ⟨z, hz, negligible_of_larger_exponent T (k + 2) D hk ?_ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← hw]
      exact hs t ht
    · apply hm.congr
      intro t
      change tsum (ArithmeticGlobalMass.pointWeight T k (1 + t)) / _ = tsum (pointWeight T (k + 2) t) / _
      rw [hw]
  · letI : CharP B p := hchar
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hprime.out.ne_zero
    let T := Localization.Away ((p : ℤ) : B)
    let u := closedPointsLocalizedEquiv B ((p : ℤ) : B)
    have hpB : ((p : ℤ) : B) = 0 := by simpa only [Int.cast_natCast] using CharP.cast_eq_zero B p
    letI : IsEmpty (MaximalSpectrum T) := ⟨fun r => (u r).2
      ((congrArg (fun b : B => b ∈ (u r).1.asIdeal) hpB).mpr (u r).1.asIdeal.zero_mem)⟩
    refine ⟨(p : ℤ), hp0, ?_, ?_⟩
    · change ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight T D t)
      refine Filter.Eventually.of_forall fun t => ?_
      have hzero : pointWeight T D t = fun _ => 0 := funext fun x => isEmptyElim x
      rw [hzero]
      exact summable_zero
    · have hmass : normalizedMass T D = fun _ => (0 : ℝ) := by
        funext t
        unfold normalizedMass
        rw [tsum_empty, zero_div]
      change Tendsto (normalizedMass T D) (𝓝[>] (0 : ℝ)) (𝓝 0)
      rw [hmass]
      exact tendsto_const_nhds

end ProfiniteDomain.TwoComponentMass
