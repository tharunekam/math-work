import AcceptedAbscissa
import Batteries.Tactic.OpenPrivate

/-!
Finite local corrections for the L-series of a Weierstrass curve over a number field.
Good-reduction Hasse roots and the local field identifications are from @carterleffen's
upstream #4069, retained by @joaonevess in #143895. We convert the credited
power-series factorization back into a polynomial identity before evaluating it at
the complex number (Nv)^(-s). Thus no evaluation of an arbitrary formal power series
at a non-nilpotent complex number is involved.
-/

open WeierstrassCurve NumberField IsDedekindDomain
open scoped Classical

namespace WPFiniteEulerCorrection

open private local_reciprocal_roots from AcceptedAbscissa

section Local

variable (R : Type*) {V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field V] [Algebra R V] [IsFractionRing R V] [hfin : Finite (IsLocalRing.ResidueField R)]

noncomputable def localCorrection (W : WeierstrassCurve V) (s : ℂ) : ℂ :=
  ((W.localPolynomial R).map (Int.castRingHom ℂ)).eval
    ((Nat.card (IsLocalRing.ResidueField R) : ℂ) ^ (-s))

/-- The numerator of the local factor at the BSD center. At good reduction this is
the residue curve's point count. At split multiplicative, nonsplit multiplicative and
additive reduction the numerators are q−1, q+1 and q respectively. -/
noncomputable def centralNumerator (W : WeierstrassCurve V) : ℕ :=
  let M := W.minimal R
  let q := Nat.card (IsLocalRing.ResidueField R)
  if M.HasGoodReduction R then Nat.card (M.reduction R).toAffine.Point
  else if M.HasSplitMultiplicativeReduction R then q-1
  else if M.HasMultiplicativeReduction R then q+1 else q

include hfin

private theorem residue_card_gt_one : 1 < Nat.card (IsLocalRing.ResidueField R) := by
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField R)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem centralNumerator_pos (W : WeierstrassCurve V) : 0 < centralNumerator R W := by
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField R)
  have hq := residue_card_gt_one R
  unfold centralNumerator
  split_ifs
  · exact Nat.card_pos
  all_goals omega

theorem localCorrection_one (W : WeierstrassCurve V) :
    localCorrection R W 1 = (centralNumerator R W : ℂ) / Nat.card (IsLocalRing.ResidueField R) := by
  have hq := residue_card_gt_one R
  have hqC : (Nat.card (IsLocalRing.ResidueField R) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hq))
  unfold localCorrection centralNumerator WeierstrassCurve.localPolynomial
  by_cases hg : (W.minimal R).HasGoodReduction R
  · simp [hg, Complex.cpow_neg_one] <;> push_cast <;> field_simp <;> ring
  by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
  · simp [hg, hs, Complex.cpow_neg_one, Nat.cast_sub (Nat.one_le_of_lt hq)] <;>
      push_cast <;> field_simp <;> ring
  by_cases hm : (W.minimal R).HasMultiplicativeReduction R
  all_goals simp [hg, hs, hm, Complex.cpow_neg_one] <;> push_cast <;> field_simp <;> ring

private theorem local_factors (W : WeierstrassCurve V) :
    ∃ a b : ℂ, ‖a‖ ≤ Real.sqrt (Nat.card (IsLocalRing.ResidueField R)) ∧
      ‖b‖ ≤ Real.sqrt (Nat.card (IsLocalRing.ResidueField R)) ∧
      ∀ s : ℂ, localCorrection R W s =
        (1 - a * (Nat.card (IsLocalRing.ResidueField R) : ℂ) ^ (-s)) *
        (1 - b * (Nat.card (IsLocalRing.ResidueField R) : ℂ) ^ (-s)) := by
  obtain ⟨a,b,ha,hb,hp⟩ := local_reciprocal_roots (R := R) W
  have hpoly : (W.localPolynomial R).map (Int.castRingHom ℂ) =
      (1 - Polynomial.C a * Polynomial.X) * (1 - Polynomial.C b * Polynomial.X) := by
    apply Polynomial.coe_injective ℂ
    simpa only [Polynomial.polynomial_map_coe, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X] using hp
  exact ⟨a,b,ha,hb,fun s ↦ by simp [localCorrection, hpoly]⟩

theorem analyticAt_localCorrection (W : WeierstrassCurve V) (s : ℂ) :
    AnalyticAt ℂ (localCorrection R W) s := by
  obtain ⟨a,b,_,_,hf⟩ := local_factors R W
  have hq : (Nat.card (IsLocalRing.ResidueField R) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α := IsLocalRing.ResidueField R)))
  rw [funext hf]
  simp only [Complex.cpow_def_of_ne_zero hq]
  fun_prop

theorem localCorrection_ne_zero (W : WeierstrassCurve V) {s : ℂ} (hs : 1/2 < s.re) :
    localCorrection R W s ≠ 0 := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  have hq : 1 < q := residue_card_gt_one R
  obtain ⟨a,b,ha,hb,hf⟩ := local_factors R W
  have hlinear (c : ℂ) (hc : ‖c‖ ≤ Real.sqrt q) : 1 - c * (q : ℂ)^(-s) ≠ 0 := by
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have hq0 : 0 < (q : ℝ) := zero_lt_one.trans hq'
    have hnorm : ‖c * (q : ℂ)^(-s)‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hq),
        Complex.neg_re, Real.rpow_neg hq0.le, ← div_eq_mul_inv]
      apply (div_lt_one (Real.rpow_pos_of_pos hq0 _)).2
      rw [Real.sqrt_eq_rpow] at hc
      exact hc.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hq' hs)
    intro he
    rw [(sub_eq_zero.mp he).symm, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  rw [hf s]
  exact mul_ne_zero (hlinear a ha) (hlinear b hb)

end Local

variable {K : Type*} [Field K] [NumberField K]

/-- Multiply the complete L-function by these polynomial factors to omit the
denominators at the selected nonarchimedean places. -/
noncomputable def correction (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : ℂ) : ℂ := ∏ v ∈ S, localCorrection (v.adicCompletionIntegers K) (E⁄(v.adicCompletion K)) s

private theorem finite_residue (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv

theorem analyticAt_correction (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : ℂ) : AnalyticAt ℂ (correction E S) s := by
  unfold correction
  exact Finset.analyticAt_fun_prod S fun v _ ↦ by
    let _ := finite_residue v
    exact analyticAt_localCorrection _ _ _

theorem correction_ne_zero (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {s : ℂ} (hs : 1/2 < s.re) : correction E S s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  let _ := finite_residue v
  exact localCorrection_ne_zero _ _ hs

/-- The exact positive rational factors by which deletion changes the central coefficient. -/
theorem correction_one (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    correction E S 1 = ∏ v ∈ S,
      (centralNumerator (v.adicCompletionIntegers K) (E⁄(v.adicCompletion K)) : ℂ) /
        (v.asIdeal.absNorm : ℂ) := by
  unfold correction
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  let _ := finite_residue v
  rw [← BSDResearch.local_card_eq_norm v]
  exact localCorrection_one _ _

/-- The incomplete and complete normalizations have identical central analytic order.
The correction scales the leading Laurent coefficient by its actual value at one. -/
theorem central_invariants (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (L : ℂ → ℂ) (hL : MeromorphicAt L 1) :
    meromorphicOrderAt (correction E S * L) 1 = meromorphicOrderAt L 1 ∧
    meromorphicTrailingCoeffAt (correction E S * L) 1 =
      correction E S 1 * meromorphicTrailingCoeffAt L 1 := by
  have han := analyticAt_correction E S 1
  have hn := correction_ne_zero E S (s := 1) (by norm_num)
  exact ⟨meromorphicOrderAt_mul_of_ne_zero han hn,
    (han.meromorphicAt.meromorphicTrailingCoeffAt_mul hL).trans
      (congrArg (· * meromorphicTrailingCoeffAt L 1) (han.meromorphicTrailingCoeffAt_of_ne_zero hn))⟩

end WPFiniteEulerCorrection

#print axioms WPFiniteEulerCorrection.centralNumerator_pos
#print axioms WPFiniteEulerCorrection.localCorrection_one
#print axioms WPFiniteEulerCorrection.correction_one
#print axioms WPFiniteEulerCorrection.analyticAt_localCorrection
#print axioms WPFiniteEulerCorrection.localCorrection_ne_zero
#print axioms WPFiniteEulerCorrection.analyticAt_correction
#print axioms WPFiniteEulerCorrection.correction_ne_zero
#print axioms WPFiniteEulerCorrection.central_invariants
